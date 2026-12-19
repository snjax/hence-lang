"""Compile and replay Fixed account methods at the local Ledger storage layout.

Input is trusted Lean. Declare a State record, Fixed methods and their normal
ABI types. The record's total : Nat and balance : Nat → Nat fields are stored
at slots 1 and 2 + owner. Field names can be configured. Method names, aliases
and order come from the API. Views must be exact projections. Local actions
accept uint256 arguments and update both total and the sender's balance
using checked results. Use `if k = msg.sender then value else s.balance k`
for the balance update. The certificate checks the whole resulting function.
Each update can emit a declared event with fixed-width fields from constants,
ABI arguments, msg.sender and msg.time. Replay verifies the complete journal.
Annotate a local action with : bool to acknowledge success with ABI true.
A rejected update still reverts. An unannotated action returns no bytes.
A transfer takes (address, uint256) and preserves total. Import
Hence.DSL.Fixed.Transfer to write its body as follows.

    let moved ← transferUnits s.balance msg.sender to n
    update s { balance = moved }

Transfers require enough balance even when the recipient is the sender.
The public accounts profile admits a UInt[address, address] field for
assignments of the form limits[msg.sender, spender] = amount and getters
like s.limits owner spender. With --conserve, an action with arguments
(address, address, uint256) can consume a permission simultaneously:

    update s { balance[owner] -= n, balance[dst] += n, limits[owner, msg.sender] -= n }

By default all permissions are finite, even 2^256 - 1, and a transfer
back to the owner consumes the permission. Write
`limits[owner, msg.sender] -= n unless max` to keep 2^256 - 1 unchanged.
All balance checks still apply. Pair slots use LP.limit. Recovering the table
across writes requires distinct slots for the pairs in the history
(Accounts.Covers). Histories that spend a permission use this same
separation premise. No global injectivity of Keccak is assumed.

By default, the runtime expects a state satisfying Accounts.Ready. Supply
--deploy on both commands to also certify a zero-argument constructor named
init which returns zero for the total and every balance. For example,

    def init : Constructor State := boot [] (fun _ => Flow.done {})

Add --conserve alongside --deploy to prove supply equals the sum of
balances on finite direct call histories as described above, including
failures and arbitrary gas. The checker infers the delta for each action.
The net change across the affected balances must match the supply delta.
Only this mode can use the proven supply bound to eliminate redundant
overflow and underflow checks in equal-delta updates and transfers.
Use the same policy when verifying. The contract address must lie outside
the precompiles. The property does not constrain who can issue balances.

Example usage with the interface from test_fixed_accounts.py:

    python3 scripts/fixed_accounts.py build Shares.lean out/shares
    python3 scripts/fixed_accounts.py verify Shares.lean out/shares
"""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import verify

sys.path.insert(0, str(verify.ROOT))
from backend import checked, constructor, fixed, fixed_update_image, fixed_updates, generate, lift

MODULES = ("Hence.IR.Auto.Batch.AccountLayout", "Hence.DSL.Fixed.Syntax", "Hence.DSL.Fixed.Json")
FILES = ("runtime.hex", "Certificate.lean", "abi.json")


PUBLIC_ABI = """def abi : Interface := ⟨[], methods.map Endpoint.header, columns.events⟩
def publicABI := match abi.json with
  | .arr entries => Lean.Json.arr (entries.extract 1 entries.size)
  | other => other"""


def source(path, total="total", balance="balance", *, deploy=False):
    ns = path.stem
    if path.suffix != ".lean" or any("." in part for part in (ns, total, balance)):
        raise ValueError("expected Namespace.lean with simple field names")
    fixed.validate_names(ns, total, balance)
    imports = "".join(f"import {m}\n" for m in MODULES)
    initializer = f"abbrev ctor := _root_.{ns}.init" if deploy else ""
    return imports + path.read_text() + f"""
namespace Hence.Request
open EVM DSL.Fixed IR IR.Auto IR.Auto.Batch
set_option maxRecDepth 32000
export _root_.{ns} (methods)
-- Apply the same domain checks to handwritten endpoints as to the public profile.
private def checkedCondition : _root_.{ns}.State → Prop := declared_invariant {ns}
{initializer}
def columns : Accounts.Columns _root_.{ns}.State :=
  ⟨_root_.{ns}.State.{total}, _root_.{ns}.State.{balance}, declared_events {ns}, fun _ _ _ => 0⟩
def fields := ((methods.filter (·.header.view)).map Accounts.propose).map (Accounts.field columns)
{PUBLIC_ABI}
end Hence.Request
"""


@dataclass(frozen=True)
class AccountGetters(fixed.Getters):
    pairs: tuple[str, ...]

    def arity(self, row):
        return 2 if row.name in self.pairs else super().arity(row)

    def emit(self, arm, emit, *, arg, reject, reply):
        ordinary = fixed.Getters(tuple(row for row in self.rows if row.name not in self.pairs))
        ordinary.emit(arm, emit, arg=arg, reject=reject, reply=reply)
        for name in self.pairs:
            arm(name, fixed_updates.address_checks(["address", "address"], reject))
            # The hash input already occupies 64 bytes. Return exactly one.
            emit("4 LOAD 0 STORE 36 LOAD 32 STORE 64 0 KECCAK 1 161 SHL OR SLOAD 0 STORE 32 0 RETURN")


def infer(model):
    helpers = "\n".join("section\n" + "\n".join(
        line for line in path.read_text().splitlines() if not line.startswith("import "))
        + "\nend\n" for path in (fixed.DRIVER, fixed.GETTERS, fixed_updates.DRIVER))
    request = model + helpers + """
namespace Hence.Request
#eval abi.catalogue
#eval IR.Auto.Surface.getters fields
#eval IO.println publicABI.compress
#eval IR.Auto.Update.exportPlans (infer_accounts methods using columns)
end Hence.Request
"""
    raw = fixed._lake("env", "lean", "--stdin", source=request)
    catalogue, rows, abi, plans = map(json.loads, raw.splitlines()[-4:])
    methods, _ = fixed.catalogue(catalogue)
    if not methods:
        raise ValueError("expected at least one Fixed method")
    getters = fixed.Getters.parse(rows)
    pairs = tuple(name for name in getters.names if methods[name][1] == 2)
    if pairs:
        getters = AccountGetters(getters.rows, pairs)
    result = methods, getters, abi
    return (*result, plans) if plans else result


def certificate(image, *, deploy=False, conserve=False, funded=False, pairs=()):
    if conserve and not deploy:
        raise ValueError("--conserve requires --deploy")
    entries = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc, _, _ in image.route_arms)
    widths = [size for _, _, _, size in image.route_arms]
    tags = [tag for tag, _, _, _ in image.arms]
    writes = image.action_indices
    reads = [i for i in range(len(tags)) if i not in writes and i not in pairs]
    traces = ",\n".join(lift.trace(image.code, image.body_pc[i]) for i in reads)
    actions = ",\n".join(lift.guarded(image.code, image.body_pc[i], arithmetic=True)
                          for i in writes)
    pre = " (Accounts.Funded columns)" if funded else ""
    declaration = (f"theorem runtime : Accounts.Methods columns code methods{pre} :=" if deploy
                   else "theorem certified : Delivery :=")
    if writes or pairs:
        assembly = "Accounts.assemble"
        extra = ""
        if pairs:
            # Two address guards precede the query. Lean checks both guards
            # and the exact position of the first lifted instruction.
            queries = ",\n".join(lift.read_memory(image.code, image.body_pc[i] + 18) for i in pairs)
            assembly = f"Accounts.assemblePairs (pairs := {list(pairs)}) (queries := [{queries}])"
            extra = " rfl rfl (by decide +kernel) (by replay_pair_reads)"
        proof = f"""def actions : List FrameProof.WidthGuard.Trace := [{actions}]
{declaration}
  {assembly} (reads := {reads}) (writes := {list(writes)}) (actions := actions)
    (ts := traces) (tags := tags) entries destinations wired rfl rfl rfl
    (by verify_read_paths) (by replay_reads) rfl (by verify_guard_paths) (by replay_accounts columns){extra}"""
    else:
        proof = f"""{declaration}
  Accounts.certify (ts := traces) (tags := tags) entries destinations
    (by verify_read_paths) (by replay_reads) wired rfl"""
    if deploy:
        proof += f"""
theorem deploymentBytes : Timed.checked initCode code Accounts.fresh = true := by decide +kernel
theorem startsEmpty : ∀ r, ∃ a, Timed.invoke ctor r [] = .done a ∧ Accounts.EmptyBook columns a :=
  fun _ => ⟨_, rfl, rfl, rfl⟩
theorem deployed : Accounts.Package columns initCode code ctor methods{pre} :=
  Accounts.deliver deploymentBytes (by decide +kernel) rfl startsEmpty runtime"""
        if conserve:
            proof += """
theorem issued : Accounts.Conserved columns initCode code ctor methods :=
  ⟨deployed, by verify_supply methods using columns⟩
theorem certified : Delivery := ⟨issued, issued.histories⟩"""
        else:
            proof += "\ntheorem certified : Delivery := deployed"
    return f"""import Expected
namespace Hence.Request
open EVM DSL.Fixed IR IR.Auto IR.Auto.Batch
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000
def router : Bucket.Plan := {{ {image.routing}, methods := [{entries}], fallback := none }}
def rows : List FixedEntry.Row := router.methods.zip {widths}
def traces : List WP.Trace := [{traces}]
def tags : List Nat := {tags}
theorem destinations : jumpdests code = {generate.jumpdests(image.code)} := by decide +kernel
theorem wired : methods.map (fun d => FixedEntry.tag d.header) = tags := by decide +kernel
theorem entries : FixedEntry.Checked code router (methods.map Endpoint.header) rows := by
  refine ⟨by verify_gated_router destinations, rfl, by decide +kernel, ?_, by decide +kernel⟩
  exact Batch.Views.wireSizes wired (by decide +kernel)
{proof}
end Hence.Request
"""


class Updates(fixed_updates.Updates):
    """Plan columns 0 and 1 are total and balance. Column 2 is a pair."""

    # The account emitter derives keys from addresses and preserves hash scratch.
    supports_staging = False
    keys = ("1", "CALLER 2 ADD")
    recipient = "4 LOAD 2 ADD"

    def __init__(self, plans, *, conserve=False):
        # Hash input occupies the first two words. Append the event payload
        # after them and keep LOG sharing restricted to compatible ranges.
        super().__init__([dict(row, log_offset=64) if self.grant(row) or self.delegated(row)
                          else row for row in plans])
        self.conserve = conserve and any(
            row["types"] == ["address", "uint256"] or self.delegated(row) or self.resize(row)
            for row in plans)

    @staticmethod
    def grant(row):
        return row["types"] == ["address", "uint256"] and row["writes"] == [[2, ["arg", 1]]]

    @staticmethod
    def delegated(row):
        return (row["types"] == ["address", "address", "uint256"]
                and row["writes"] == [[2, ["temp", 0]]]
                and any(row["tests"] == [[op, ["slot", 2], ["arg", 2]]]
                        for op in ("sub", "subFinite")))

    @staticmethod
    def resize(row):
        """Recognize the two equal deltas in either bind order."""
        tests = row["tests"]
        if len(tests) != 2 or len(row["writes"]) != 2:
            return
        op, slot, delta = tests[0]
        if op not in ("add", "sub") or delta[0] != "arg":
            return
        for i in (0, 1):
            if (slot == ["slot", i] and tests[1] == [op, ["slot", 1-i], delta]
                    and dict(row["writes"]) == {0: ["temp", i], 1: ["temp", 1-i]}):
                return op, delta

    @classmethod
    def operand(cls, x, depth=0):
        if x[0] == "slot":
            return f"{cls.keys[x[1]]} SLOAD"
        return fixed_updates.source_word(x, depth)

    def debit(self, amount, emit, reject):
        # Keep [balance, amount, key, amount] until the comparison,
        # then [balance - amount, key, amount] for the pair of writes.
        emit(f"{amount} {self.keys[1]} DUP2 DUP2 SLOAD DUP2 DUP2 LT {reject} SUB")

    def emit(self, name, arm, emit, *, reject, done, event=None):
        row = self.rows[name]

        def finish():
            if row["logs"]:
                # Inference only allows constants, call arguments and context.
                fixed_updates.emit_effects(dict(row, tests=[], writes=[]), emit, reject, done, event)
            else:
                emit(done)

        arm(name, fixed_updates.address_checks(row["types"], reject))
        if self.delegated(row):
            if not self.conserve:
                raise ValueError("delegated transfers require --conserve")
            emit("68 LOAD 4 LOAD 0 STORE CALLER 32 STORE 64 0 KECCAK 1 161 SHL OR")
            if row["tests"][0][0] == "subFinite":
                # Mask the permission debit by shifting n right by 256 iff available+1 wraps.
                emit("DUP1 SLOAD DUP3 DUP2 1 ADD ISZERO 8 SHL SHR SWAP1")
            else:
                emit("DUP2 DUP2 SLOAD")
            emit(f"DUP2 DUP2 LT {reject} SUB SWAP1 SSTORE")
            emit(f"4 LOAD 2 ADD DUP2 DUP2 SLOAD DUP2 DUP2 LT {reject} SUB SWAP1 SSTORE")
            emit("36 LOAD 2 ADD SWAP1 DUP2 SLOAD ADD SWAP1 SSTORE")
            finish()
            return
        if self.grant(row):
            emit("36 LOAD CALLER 0 STORE 4 LOAD 32 STORE 64 0 KECCAK 1 161 SHL OR SSTORE")
            finish()
            return
        if row["types"] == ["address", "uint256"]:
            # Read the recipient *after* debiting, including on aliases.
            # After debiting n the remaining supply bounds every credit base.
            src, dst = self.keys[1], self.recipient
            if self.conserve:
                self.debit("36 LOAD", emit, reject)
                emit(f"SWAP1 SSTORE {dst} SWAP1 DUP2 SLOAD ADD SWAP1 SSTORE")
            else:
                emit(f"36 LOAD {src} SLOAD {checked.GUARDS['SUB!']} {reject} {src} SSTORE")
                emit(f"36 LOAD {dst} SLOAD {checked.GUARDS['ADD!']} {reject} {dst} SSTORE")
            finish()
            return
        if self.conserve and (resize := self.resize(row)):
            # The larger operand (supply) controls overflow. The smaller
            # one (balance) controls underflow. Store supply first in both.
            op, delta = resize
            amount = self.operand(delta)
            supply, balance = self.keys
            if op == "add":
                emit(f"{amount} DUP1 {supply} SLOAD {checked.GUARDS['ADD!']} {reject}")
                emit(f"{supply} SSTORE {balance} SWAP1 DUP2 SLOAD ADD SWAP1 SSTORE")
            else:
                self.debit(amount, emit, reject)
                emit(f"SWAP2 {supply} SLOAD SUB {supply} SSTORE SSTORE")
            finish()
            return
        for op in fixed_updates.requirements(row["tests"], reject, resolve=self.operand, flip_mul=False):
            emit(op)
        depth = fixed_updates.results(row["tests"])
        for index, (k, value) in enumerate(row["writes"]):
            reused = any(rhs == value for _, rhs in row["writes"][index + 1:])
            if not reused and value == ["temp", depth - 1]:
                depth -= 1
            else:
                emit(self.operand(value, depth))
            emit(f"{self.keys[k]} SSTORE")
        finish()


def emit(methods, getters, abi, plans=(), *, deploy=False, conserve=False,
         expected_calls=None, call_weights=None, match_code=None):
    order = [r["name"] for r in abi if r["type"] == "function"]
    pairs = [i for i, name in enumerate(order) if name in getattr(getters, "pairs", ())]
    def compile_image(updates):
        image = fixed_update_image.compile_runtime(
            updates, getters=getters, methods=methods, order=order,
            expected_calls=expected_calls, call_weights=call_weights, match_code=match_code)
        # Outside the dispatch search range the linker returns its default
        # image regardless of match_code. Check that path here as well.
        if match_code is not None and image.code != match_code:
            raise ValueError("runtime.hex differs from local compilation")
        return image

    updates = Updates(plans, conserve=conserve)
    try:
        image = compile_image(updates)
    except ValueError as error:
        # Archived packages checked both possible overflows. Match the
        # original bytes and proof text, then replay the same policy.
        # Delegated transfers never had an unconserved image. Do not
        # obscure a runtime mismatch with a spurious --conserve error.
        if (match_code is None or not updates.conserve or "runtime.hex" not in str(error)
                or any(updates.delegated(row) for row in plans)):
            raise
        updates = Updates(plans)
        image = compile_image(updates)
    files = {"runtime.hex": image.code.hex() + "\n",
             "Certificate.lean": certificate(image, deploy=deploy, conserve=conserve, funded=updates.conserve, pairs=pairs),
             "abi.json": json.dumps(abi, indent=2) + "\n"}
    if deploy:
        files["creation.hex"] = constructor.creation(image.code, [], []).hex() + "\n"
    return files


def statements(model, files, *, deploy=False, conserve=False, condition=False):
    if conserve and not deploy:
        raise ValueError("--conserve requires --deploy")
    if ("creation.hex" in files) != deploy:
        raise ValueError("creation.hex must be present exactly when --deploy is requested")
    code = bytes.fromhex(files["runtime.hex"].strip().removeprefix("0x"))
    delivery = "def Delivery : Prop := IR.Auto.Batch.Accounts.Methods columns code methods"
    if deploy:
        init = bytes.fromhex(files["creation.hex"].strip().removeprefix("0x"))
        predicate = ("IR.Auto.Batch.Accounts.Conserved columns initCode code ctor methods ∧ "
                     "IR.Auto.Batch.Accounts.Histories columns initCode ctor" if conserve else
                     "IR.Auto.Batch.Accounts.Package columns initCode code ctor methods")
        delivery = f"""def initCode : EVM.Bytes := {list(init)}
def Delivery : Prop := {predicate}"""
    if condition:
        if not (deploy and conserve):
            raise ValueError("declared account conditions require deployment and supply conservation")
        delivery += """
def Checked : Prop :=
  IR.Auto.Batch.Accounts.Checked columns initCode code ctor methods invariantOfSource"""
    expected = model + f"""
namespace Hence.Request
def code : EVM.Bytes := {list(code)}
{delivery}
#eval IO.println ("ABI " ++ publicABI.compress)
end Hence.Request
"""
    result = """Checked :=
  ⟨certified.1, certified.2, by
    intro s sum
    first | exact sum | exact True.intro⟩""" if condition else "Delivery := certified"
    binding = f"""import Expected
import Certificate
namespace Hence.Request
theorem delivered : {result}
#print axioms delivered
end Hence.Request
"""
    return {"Expected.lean": expected, "Request.lean": binding}


def check(model, files, *, deploy=False, conserve=False, condition=False):
    local = statements(model, files, deploy=deploy, conserve=conserve, condition=condition)
    with TemporaryDirectory() as tmp:
        verify.replay(files, Path(tmp), local["Expected.lean"], local["Request.lean"])
    return len(bytes.fromhex(files["runtime.hex"].strip().removeprefix("0x")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "verify"))
    parser.add_argument("source", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--total", default="total", help="name of the total supply field")
    parser.add_argument("--balance", default="balance", help="name of the balance function field")
    parser.add_argument("--deploy", action="store_true", help="certify creation.hex with empty initial balances")
    parser.add_argument("--conserve", action="store_true",
                        help="prove sum of balances = total after deployment and every call")
    args = parser.parse_args()
    if args.conserve and not args.deploy:
        parser.error("--conserve requires --deploy")
    fixed._lake("build", *MODULES)
    model = source(args.source, args.total, args.balance, deploy=args.deploy)
    if args.action == "build":
        files = emit(*infer(model), deploy=args.deploy, conserve=args.conserve)
    else:
        files = {key: (args.directory / key).read_text() for key in FILES}
        if (args.directory / "creation.hex").is_file():
            files["creation.hex"] = (args.directory / "creation.hex").read_text()
    size = check(model, files, deploy=args.deploy, conserve=args.conserve)
    if args.action == "build":
        args.directory.mkdir(parents=True, exist_ok=False)
        for key, value in files.items():
            (args.directory / key).write_text(value)
    mode = ("Verified creation with empty balances." if args.deploy
            else "Requires Accounts.Ready, no constructor.")
    if args.conserve:
        mode += " Supply equals the sum of balances on direct histories satisfying Accounts.Separated."
    print(f"Verified {size} runtime bytes for local Ledger slots. {mode}")


if __name__ == "__main__":
    main()
