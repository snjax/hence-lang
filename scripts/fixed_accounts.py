"""Compile and replay Fixed account methods at the local Ledger storage layout.

Input is trusted Lean. Declare a State record, Fixed methods and their normal
ABI types. The record's total : Nat and balance : Nat → Nat fields are stored
at slots 1 and 2 + owner. Field names can be configured. Method names, aliases
and order come from the API. Views must be exact projections. Local actions
accept uint256 arguments and update both total and the sender's balance
using checked results. Use `if k = msg.sender then value else s.balance k`
for the balance update. The certificate checks the whole resulting function.
The two projected fields exhaust this layout. Supply conservation, minting
rights and initialization are separate policies.

This produces a runtime for already represented state, with no constructor.
Example usage with the interface from test_fixed_accounts.py:

    python3 scripts/fixed_accounts.py build Shares.lean out/shares
    python3 scripts/fixed_accounts.py verify Shares.lean out/shares
"""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import verify

sys.path.insert(0, str(verify.ROOT))
from backend import fixed, fixed_update_image, fixed_updates, generate, lift

MODULES = ("FormalEVM.IR.Auto.Batch.AccountWrites", "FormalEVM.DSL.Fixed.Syntax", "FormalEVM.DSL.Fixed.Json")
FILES = ("runtime.hex", "Certificate.lean", "abi.json")


def source(path, total="total", balance="balance"):
    ns = path.stem
    if path.suffix != ".lean" or any("." in part for part in (ns, total, balance)):
        raise ValueError("expected Namespace.lean with simple field names")
    fixed.validate_names(ns, total, balance)
    imports = "".join(f"import {m}\n" for m in MODULES)
    return imports + path.read_text() + f"""
namespace FormalEVM.Request
open EVM DSL.Fixed IR IR.Auto IR.Auto.Batch
set_option maxRecDepth 32000
abbrev methods := _root_.{ns}.methods
def columns : Accounts.Columns _root_.{ns}.State :=
  ⟨_root_.{ns}.State.{total}, _root_.{ns}.State.{balance}⟩
def fields := ((methods.filter (·.header.view)).map Accounts.propose).map (Accounts.field columns)
def abi : Interface := ⟨[], methods.map Endpoint.header, []⟩
def publicABI := Lean.toJson (abi.methods.map Header.json)
end FormalEVM.Request
"""


def infer(model):
    helpers = "\n".join("section\n" + "\n".join(
        line for line in path.read_text().splitlines() if not line.startswith("import "))
        + "\nend\n" for path in (fixed.DRIVER, fixed.GETTERS, fixed_updates.DRIVER))
    request = model + helpers + """
namespace FormalEVM.Request
#eval abi.catalogue
#eval IR.Auto.Surface.getters fields
#eval IO.println publicABI.compress
#eval IR.Auto.Update.exportPlans (infer_accounts methods using columns)
end FormalEVM.Request
"""
    raw = fixed._lake("env", "lean", "--stdin", source=request)
    catalogue, rows, abi, plans = map(json.loads, raw.splitlines()[-4:])
    methods, _ = fixed.catalogue(catalogue)
    if not methods:
        raise ValueError("expected at least one Fixed method")
    result = methods, fixed.Getters.parse(rows), abi
    return (*result, plans) if plans else result


def certificate(image):
    entries = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc, _, _ in image.arms)
    widths = [size for _, _, _, size in image.arms]
    tags = [tag for tag, _, _, _ in image.arms]
    writes = image.action_indices
    reads = [i for i in range(len(tags)) if i not in writes]
    traces = ",\n".join(lift.trace(image.code, image.body_pc[i]) for i in reads)
    actions = ",\n".join(lift.trace(image.code, image.body_pc[i], effects=True, arithmetic=True)
                          for i in writes)
    if writes:
        proof = f"""def actions : List FrameProof.Flow := [{actions}]
theorem certified : Delivery :=
  Accounts.assemble (reads := {reads}) (writes := {list(writes)}) (actions := actions)
    (ts := traces) (tags := tags) entries destinations wired rfl rfl rfl
    (by verify_read_paths) (by replay_reads) rfl (by verify_write_paths) (by replay_accounts columns)"""
    else:
        proof = """theorem certified : Delivery :=
  Accounts.certify (ts := traces) (tags := tags) entries destinations
    (by verify_read_paths) (by replay_reads) wired rfl"""
    return f"""import Expected
namespace FormalEVM.Request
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
end FormalEVM.Request
"""


class Updates(fixed_updates.Updates):
    """Only two logical slots are needed for a caller-indexed update."""

    keys = ("1", "CALLER 2 ADD")

    @classmethod
    def operand(cls, x, depth=0):
        if x[0] == "slot":
            return f"{cls.keys[x[1]]} SLOAD"
        return fixed_updates.source_word(x, depth)

    def emit(self, name, arm, emit, *, reject, done):
        row = self.rows[name]
        arm(name)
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
        emit(done)


def emit(methods, getters, abi, plans=()):
    image = fixed_update_image.compile_runtime(Updates(plans), getters=getters, methods=methods,
                                               order=[r["name"] for r in abi])
    return {"runtime.hex": image.code.hex() + "\n", "Certificate.lean": certificate(image),
            "abi.json": json.dumps(abi, indent=2) + "\n"}


def check(model, files):
    code = bytes.fromhex(files["runtime.hex"].strip().removeprefix("0x"))
    expected = model + f"""
namespace FormalEVM.Request
def code : EVM.Bytes := {list(code)}
def Delivery : Prop :=
  if methods.all (·.header.view) then IR.Auto.Batch.Accounts.Certified columns code methods
  else IR.Auto.Batch.Accounts.Runtime columns code methods
#eval IO.println ("ABI " ++ publicABI.compress)
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
theorem delivered : Delivery := certified
#print axioms delivered
end FormalEVM.Request
"""
    with TemporaryDirectory() as tmp:
        verify.replay(files, Path(tmp), expected, binding)
    return len(code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "verify"))
    parser.add_argument("source", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--total", default="total", help="name of the total supply field")
    parser.add_argument("--balance", default="balance", help="name of the balance function field")
    args = parser.parse_args()
    fixed._lake("build", *MODULES)
    model = source(args.source, args.total, args.balance)
    if args.action == "build":
        files = emit(*infer(model))
    else:
        files = {key: (args.directory / key).read_text() for key in FILES}
    size = check(model, files)
    if args.action == "build":
        args.directory.mkdir(parents=True, exist_ok=False)
        for key, value in files.items():
            (args.directory / key).write_text(value)
    print(f"Verified {size} runtime bytes for local Ledger slots. Requires Accounts.Ready, no constructor.")


if __name__ == "__main__":
    main()
