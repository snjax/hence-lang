"""Compile a trusted local Fixed contract. Treat exported files solely as data."""
import argparse
from copy import deepcopy
from lake_build import ReplayPool
from dataclasses import dataclass
import json
import os
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import auto_trust
import fixed_source

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend import constructor, fixed, fixed_dispatch, fixed_remote, fixed_update_image, fixed_updates, generate, lift, lift_remote

MODULES = ("Automation.Solver", "IR.Auto.Batch.Local", "IR.Auto.Batch.Invariant",
           "IR.Auto.InferUpdates", "IR.Auto.Batch.Layout", "DSL.Fixed.Json",
           "DSL.Fixed.Contract", "IR.Auto.Batch.Infer", "IR.Auto.Batch.FixedNetwork",
           "IR.Interaction", "IR.Auto.Batch.StorageFrame")


MIXED = ("IR.Auto.Batch.Mixed", "IR.Auto.Remote.Replay", "IR.Auto.Remote.Sequence.Replay",
         "IR.Auto.Remote.Sequence.EventReplay")


def certificate_parts(program):
    """Hoist proof-only modules when embedding a regenerated certificate.

    Expected is provided inline by the caller. Only consume the generated
    import header, leaving the theorem text byte-for-byte intact.
    """
    header = []
    offset = 0
    while program.startswith("import ", offset):
        end = program.index("\n", offset) + 1
        line = program[offset:end]
        if line != "import Expected\n":
            header.append(line)
        offset = end
    # Local reverts use Mixed dispatch but have no peer assumptions. Restore
    # its dependencies when a property supplies its own Expected module.
    if "import Hence.IR.Auto.Remote.Sequence.ErrorReplay\n" in header:
        header.extend(f"import Hence.{m}\n" for m in MIXED)
    return "".join(header), program[offset:]


def prelude(path):
    return _prelude(path.stem, path.read_text())


def pair_layout(program):
    if fixed_source.profile(program):
        return True
    return bool(re.search(r"\bstate\s+\w+\s*:\s*(?:UInt|Nat)\s*\[\s*address\s*,\s*address\s*\]", program))


def address_modules(program):
    # Only a profile hint. Lean checks the complete State type and the
    # resulting theorems refer to the original endpoints and invariant.
    if fixed_source.profile(program) or re.search(r"\bstate\s+\w+\s*:\s*(?:UInt|Nat)\s*\[\s*address\s*\]", program):
        extra = ("IR.Auto.Batch.PairLayout", "IR.Auto.Batch.PairMoves",
                 "IR.Auto.Batch.PairNetwork", "IR.Auto.Batch.PairStorageFrame") if pair_layout(program) else ()
        return ("IR.Auto.Batch.AddressLayout", "IR.Auto.Batch.AddressInit",
                "IR.Auto.Batch.AddressReplay", "IR.Auto.Batch.AddressInvariant",
                "IR.Auto.Batch.AddressProjection", *extra)
    return ()


def inference_layout(scope, address):
    """The proposal may index a caller cell. Execution always uses the full slots."""
    prefix = scope + "." if scope else ""
    fields = prefix + ("scalarSlots" if address else "slots")
    return fields, fields + (f" with_book {prefix}accountBase" if address else "")


def _prelude(ns, program):
    fixed.validate_names(ns)
    imports = "".join(f"import Hence.{m}\n" for m in (*MODULES, *shared_modules(program), *address_modules(program)))
    return imports + program + declarations(ns, address=bool(address_modules(program)), pairs=pair_layout(program))


def abi_expression(ns, scope=""):
    """Reconstruct the complete interface from the local Lean namespace."""
    return f"({scope}abi.jsonWithErrors (declared_errors {ns.removeprefix('_root_.')}))"


def interface(ns):
    return f"""def condition : _root_.{ns}.State → Prop := declared_invariant {ns}
def events : List Event := declared_events {ns}
def abi : Interface := ⟨_root_.{ns}.init.inputs, _root_.{ns}.methods.map Endpoint.header, events⟩
"""


def declarations(ns, *, address=False, pairs=False):
    if pairs:
        if not address:
            raise ValueError("mixed pair storage requires a UInt[address] balance table")
        layout = f"""def scalarSlots := pair_prefix _root_.{ns}.State
def accountBase := pair_book _root_.{ns}.State
def pairBase := pair_field _root_.{ns}.State
noncomputable def slots (a : _root_.{ns}.State) := AddressTail.encode (scalarSlots a) (accountBase a)"""
    else:
        layout = (f"""def scalarSlots := address_prefix _root_.{ns}.State
def accountBase := address_field _root_.{ns}.State
noncomputable def slots (a : _root_.{ns}.State) := AddressTail.encode (scalarSlots a) (accountBase a)"""
                  if address else f"def slots := flat_slots _root_.{ns}.State")
    return f"""

namespace Hence.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

{layout}
{interface(ns)}end Hence.FixedRequest
"""


# The same inference request as a book build, without the proof of the
# source binding or the generated network, deployment and history proofs.
BOOK_INFERENCE = (
    "DSL.Fixed.Contract", "DSL.Fixed.Json", "EVM.Keccak",
    "IR.Auto.Batch.AddressExtension", "IR.Auto.Batch.PairMoves", "IR.Auto.Batch.PairLayout",
    "IR.Auto.Batch.Infer", "IR.Auto.Batch.AddressMoves", "IR.Auto.InferSends",
    "IR.Auto.InferRemote", "IR.Auto.ErrorABI", "IR.Auto.InferUpdates", "IR.Auto.FieldRead",
)


def book_preview(raw):
    modules = ["Hence." + m for m in BOOK_INFERENCE]
    fixed._lake("build", fixed_source.MODEL_MODULE, *modules)
    source = "".join(f"import {module}\n" for module in modules)
    source += fixed_source.declarations(raw, model_only=True)
    source += declarations(fixed_source.NAMESPACE, address=True, pairs=True)
    return propose(source, fixed_source.NAMESPACE, preview_book=True)


def propose(source, ns, *, flow_names=False, preview_book=False):
    helpers = "\n".join("section\n" + "\n".join(
        line for line in path.read_text().splitlines() if not line.startswith("import "))
        + "\nend\n" for path in (fixed.CONSTRUCTOR, fixed.DRIVER, fixed.GETTERS, fixed_updates.DRIVER))
    address = preview_book or bool(address_modules(source))
    pairs = preview_book or pair_layout(source)
    source_book = preview_book or fixed_source.profile(source)
    prefix, layout = inference_layout("", address)
    read_rows = "infer_address_reads" if address else "infer_reads"
    select = "def plans := infer_header_updates localActions using " + prefix
    moves = ""
    views = "def ordinaryReads := locals.filter fun d => d.header.view"
    if address:
        source = "import Hence.IR.Auto.Batch.AddressMoves\n" + source
        recognized = "moveIds"
        extra = ""
        if pairs:
            views = """def allReads := locals.filter fun d => d.header.view
def pairReadIds := infer_pair_reads allReads using pairBase
def pairReads := IR.Auto.FrameProof.pick allReads pairReadIds
def ordinaryReads := allReads.zipIdx.filterMap fun (d,i) =>
  if pairReadIds.contains i then none else some d"""
            extra = f"""def pairIds := infer_pair_moves localActions using accountBase with_pairs pairBase with_events events
def paired := infer_pair_plans (IR.Auto.FrameProof.pick localActions pairIds) using accountBase with_pairs pairBase with_events events
#eval IO.println (Lean.toJson (pairReads.map (·.header.name))).compress
#eval IR.Auto.Update.exportActions paired (declared_errors {ns})"""
            recognized = "(moveIds ++ pairIds)"
        select = f"""def moveIds := infer_address_moves localActions using accountBase with_events events
def moved := infer_move_plans (IR.Auto.FrameProof.pick localActions moveIds) using accountBase with_events events
{extra}
def ordinary := localActions.zipIdx.filterMap fun (d,i) => if {recognized}.contains i then none else some d
def plans := infer_book_updates ordinary using {layout}"""
        moves = f"#eval IR.Auto.Update.exportActions moved (declared_errors {ns})"
    if flow_names:
        # Query the elaborated State. Table fields need not be declared last.
        from fixed_infer_flows import layout_query
        helpers += layout_query(ns, address, pairs)
    if source_book:
        helpers += f'\n#eval IO.println ("HENCE_PROBES " ++ (Lean.toJson (_root_.{ns}.model.rows.map (·.early))).compress)\n'
    request = "import Hence.IR.Auto.InferRemote\nimport Hence.IR.Auto.InferSends\n" + source + helpers + f"""
namespace Hence.FixedRequest
def remotes := infer_remotes _root_.{ns}.methods using {prefix}
def headers := infer_interfaces _root_.{ns}.methods using {prefix}
def sends := infer_sends _root_.{ns}.methods using {layout}
def signatures := infer_call_interfaces _root_.{ns}.methods using {layout}
def locals := _root_.{ns}.methods.filter fun d =>
  !(remotes.any fun r => r.name == d.header.name) && !(sends.any fun r => r.name == d.header.name)
{views}
def fields := {read_rows} ordinaryReads using {layout}
def localActions := locals.filter fun d => !d.header.view
{select}
{moves}
#eval IO.println (Lean.toJson (headers.map DSL.Fixed.Header.name)).compress
#eval IR.Auto.RemotePlan.exportPlans remotes
#eval IR.Auto.SendPlan.exportPlans sends
#eval IR.Auto.Update.exportCalls (infer_send_updates _root_.{ns}.methods using {layout}) (declared_errors {ns})
#eval IO.println (Lean.toJson (signatures.map DSL.Fixed.Header.canonical)).compress
#eval IR.Auto.Batch.Timed.printPlan _root_.{ns}.init {prefix}{" (some accountBase)" if address else ""}
#eval IR.Auto.Surface.getters fields
#eval IR.Auto.Update.exportActions plans (declared_errors {ns})
#eval abi.catalogue
#eval IO.println {abi_expression(ns)}.compress
#eval IO.println (Lean.toJson (abi.methods.map DSL.Fixed.Header.name)).compress
end Hence.FixedRequest
"""
    out = fixed._lake("env", "lean", "--stdin", source=request)
    headers, remotes, sends, effects, signatures, plan, reads, actions, rows, abi, names = map(
        json.loads, out.splitlines()[-11:])
    if any(row.get("type") == "error" for row in abi) and shared_modules(source):
        raise ValueError("typed guards are not supported with shared arithmetic")
    if address:
        actions = [fixed_updates.book_row(row, plan["width"]) for row in actions]
    if pairs:
        pair_reads = tuple(json.loads(out.splitlines()[-14]))
        reads.extend([name] for name in pair_reads)
        reads.sort(key=lambda row: names.index(row[0]))
        getters = fixed.PairGetters.parse(reads, pair_reads)
        actions.extend(dict(row, pairBase=plan["width"]) for row in json.loads(out.splitlines()[-13]))
    else:
        getters = fixed.Getters.parse(reads)
    if address:
        actions.extend(fixed_updates.move_row(row, plan["width"]) for row in json.loads(out.splitlines()[-12]))
        actions.sort(key=lambda row: names.index(row["name"]))
    if source_book:
        probes, = (json.loads(line.removeprefix("HENCE_PROBES ")) for line in out.splitlines()
                   if line.startswith("HENCE_PROBES "))
        by_name = dict(zip(names, probes, strict=True))
        for row in actions:
            if row.get("errors"):
                row["probe"] = by_name[row["name"]]
    if address and any(r["output"] is not None for r in remotes):
        raise ValueError("indexed balances do not yet support remote return values")
    tails = {row["name"]: row for row in effects}
    if len(tails) != len(effects):
        raise ValueError("duplicate post-call continuation")
    for row in sends:
        effect = tails.pop(row["name"], None)
        # The caller cell can be read between calls even when state is
        # unchanged. Keep purely scalar swaps eligible for path sharing.
        if address and (effect or any(
                operand == ["slot", plan["width"]]
                for step in row.get("following", ())
                for _, a, b in step.get("before", ()) for operand in (a, b))):
            row["senderBase"] = plan["width"]
        if effect:
            if effect.get("before"):
                row["before"] = effect["before"]
            if effect.get("beforeErrors"):
                row["errors"] = effect["beforeErrors"]
            row["effect"] = {k: effect[k] for k in ("tests", "writes", "logs")}
    if tails:
        raise ValueError("post-call continuation without a CALL")
    # Preserve the exact declared ABI for review, independently of the wire plan.
    calls = deepcopy(sends)
    steps = (step for row in calls for step in (row, *row.get("following", [])))
    for step, signature in zip(steps, signatures, strict=True):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*\((?:(?:address|uint256)(?:,(?:address|uint256))*)?\)", signature):
            raise ValueError(f"unsupported external signature {signature!r}")
        step["signature"] = signature
    requests = (step for row in remotes for step in (row, *row.get("following", [])))
    for r, header in zip(requests, headers, strict=True):
        fixed.validate_names(header)
        r["method"] = header
    methods, _ = fixed.catalogue(rows)
    if not methods:
        raise ValueError("expected a nonempty Fixed API")
    result = (plan, getters, fixed_updates.Updates(actions),
              {name: methods[name] for name in names}, abi, remotes, sends, calls)
    if flow_names:
        info, = (json.loads(line.removeprefix("HENCE_SLOTS ")) for line in out.splitlines() if line.startswith("HENCE_SLOTS "))
        return result, info
    return result


def inline_semantics(proof):
    """Reproduce how older certificates replayed the same local proof inline.
    The input must be compiler output, never text read from the package."""
    for helper, theorem in (("readSemantics", "remotes"), ("moveSemantics", "calls")):
        split = f"theorem {helper} : "
        if split not in proof:
            continue
        before, rest = proof.split(split, 1)
        stop = f"theorem {theorem} : "
        statement, after = rest.split(stop, 1)
        if statement.endswith(" := True.intro\n"):
            before = before.removesuffix("def remoteTraces : List Remote.Hint := []\n")
        else:
            replay = statement.split(" := by\n", 1)[1].rstrip()
            after = after.replace(f"  exact {helper}", replay, 1)
        proof = before + stop + after
    return proof


def method_semantics(dsl, indices, tactic, *, reads, split, local_rules=""):
    """Replay independent methods in separate Lean declarations.

    Use the original trace list for both path checking and scheduling.  The
    aggregate proof must reduce to the exact original ordered obligations,
    including the final True for two empty lists.
    """
    family, ids, traces, prefix = (("Remote", "remoteIds", "remoteTraces", "read") if reads else
                                   ("Remote.Sequence", "sendIds", "callTraces", "move"))

    def goal(methods, paths):
        return f"""obligations ({family}.Semantics
    (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots) slots)
    (pick {dsl}.methods {methods}) {paths}"""

    full = f"theorem {prefix}Semantics : {goal(ids, traces)}"
    if not split or len(indices) < 2:
        return f"{local_rules}{full} := by\n  {tactic}\n"
    # addWrite exposes a single trace by definitional reduction. Unfolding
    # the complete table again in simp would visit every sibling method.
    one = tactic.replace(f"[{traces}, ", "[", 1)
    lemmas = []
    for pos, index in enumerate(indices):
        ty = goal(f"[{index}]", f"(({traces}.drop {pos}).take 1)")
        lemmas.append(f"{local_rules}theorem {prefix}Step{pos} : {ty} := by\n  {one}\n")
    proof = "True.intro"
    for pos in reversed(range(len(indices))):
        proof = f"⟨{prefix}Step{pos}.1, {proof}⟩"
    return "".join(lemmas) + f"{full} :=\n  {proof}\n"


def remote_methods(dsl, out, methods, remotes, *, split=True, address=False, window=False):
    # Kernel reduction of Keccak inside an open VM path is expensive. Check each
    # external selector once in a closed theorem, then rewrite the symbolic paths.
    names, tags = [], []
    for method, types, tag in dict.fromkeys(
            (r["method"], fixed_remote.argument_types(r), r["tag"]) for r in fixed_remote.steps(remotes)):
        name = f"selector{len(names)}"
        names.append(name)
        args = fixed_remote.fields(types)
        tags.append(f"theorem {name} : EVM.methodID (⟨{json.dumps(method)},[{args}],"
                    f"[.scalar .uint],true⟩ : DSL.Fixed.Header).canonical = {tag} := by decide +kernel")
    lemmas = "\n".join(tags)
    replay = "replay_remote_inputs" if any(r.get("inputs") for r in remotes) else "replay_remote"
    computed = any("result" in r for r in remotes)
    hints = []
    for index in out.remote_indices:
        view = list(methods.values())[index][2]
        path = lift_remote.trace(out.code, out.body_pc[index], effects=not view, arithmetic=computed)
        hints.append(f"({str(view).lower()}, {path})")
    link = "Remote.Window.Linked code" if window else "Remote.Linked code router"
    if not hints:
        return f"""
def remoteIds : List Nat := []
def remoteTraces : List Remote.Hint := []
theorem readSemantics : obligations (Remote.Semantics
    (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots) slots)
    (pick {dsl}.methods remoteIds) remoteTraces := True.intro
theorem remotes : (pick {dsl}.methods remoteIds).length = remoteIds.length ∧
    ∀ d ∈ pick {dsl}.methods remoteIds, {link}
      (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots) slots d := by
  simp [remoteIds, pick]
"""
    rules = f"remoteTraces, slots, Safe, condition, readWord, {', '.join(names)}"
    if address:
        rules += ", scalarSlots, accountBase, AddressTail.limits, AddressTail.store, Remote.addrBound"
    scope = close = ""
    if computed:
        # Reduce each opcode before simplifying the remaining trace. Keep
        # a single zero test for both the EVM branch and the DSL condition.
        scope = ("section\nattribute [-simp] Nat.add_eq_zero_iff Nat.div_eq_zero_iff\n"
                 "attribute [local simp ↓] Remote.Trace.eval EmitOp.eval WP.Op.exec "
                 "arithmeticAdd arithmeticSub arithmeticDiv arithmeticMul\n"
                 "attribute [local simp ↓ high] Remote.readScale\n")
        close = "end\n"
        replay = "replay_checked_reads"
        rules += ", FrameProof.Words"
    semantics = method_semantics(dsl, out.remote_indices, f"{replay} [{rules}]", reads=True, split=split)
    certify = ("Remote.Window.certifyRead (traces := remoteTraces)" if window else
               "Remote.certify (ts := remoteTraces)")
    validate = "decide +kernel" if window else "verify_remote_paths"
    return f"""
{lemmas}
def remoteIds : List Nat := {list(out.remote_indices)}
def remoteTraces : List Remote.Hint := [{", ".join(hints)}]
{scope}{semantics}{close}theorem remotes : (pick {dsl}.methods remoteIds).length = remoteIds.length ∧
    ∀ d ∈ pick {dsl}.methods remoteIds, {link}
      (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots) slots d := by
  apply {certify} (indices := remoteIds) entries destinations wired
    rfl (by {validate})
  exact readSemantics
"""


def call_methods(dsl, out, sends, *, published=False, window=False, split=True, failures=(), book=False, native_hashes=False):
    hints = [lift_remote.trace(out.code, out.body_pc[i], effects=True, mixed=True, arithmetic=True,
                               published=published) for i in out.send_indices]
    narrow = any("address" in r["types"] for r in (*sends, *failures))
    tactic = "replay_sequence_inputs" if narrow else "replay_sequence"
    replay = (f"{tactic} [callTraces, slots, Safe, condition, DSL.Fixed.transfer, "
              "DSL.Fixed.transferFrom, DSL.Fixed.send, DSL.Fixed.unchanged]" if hints else "exact True.intro")
    local_rules = ""
    if failures and not sends:
        replay = f"{tactic} [callTraces, slots, Safe, condition]"
    if (failures and book) or any("senderBase" in row for row in sends):
        replay = (replay[:-1] + ", scalarSlots, accountBase, AddressTail.store, AddressTail.index, "
                  "AddressTail.indexR, AddressTail.writeR, AddressTail.limits, Remote.addrBound]")
    if failures and book and narrow:
        replay = replay[:-1] + ", AddressTail.keyOf]"
        if any("moveBase" in r for r in failures):
            replay = (replay[:-1] + ", AddressTail.observe, AddressTail.splitLimit, DSL.Fixed.transferUnits, "
                      "DSL.Fixed.Normalize.liftBind, DSL.Fixed.Normalize.bindAssoc]")
    if any(row.get("reads") for row in sends):
        replay = replay[:-1] + ", DSL.Fixed.readWord]"
    intermediate = any(step.get("before") for row in sends for step in row.get("following", ()))
    if failures or intermediate or any("effect" in row for row in sends):
        replay = replay[:-1] + ", FrameProof.Words, List.forall_mem_cons, List.not_mem_nil, false_implies]"
        logs = any(row.get("effect", {}).get("logs") for row in sends) or any(r["logs"] for r in failures)
        if failures or logs:
            entry = ("replay_sequence_errors errors" + (" withEvents events" if logs else "")
                     if failures else "replay_sequence_events events")
            # Keep existing non-error certificate text reproducible.
            mode = " nativeHashes" if failures and native_hashes else ""
            replay = replay.replace(tactic, entry + (" narrow" if narrow else "") + mode)
            if narrow:
                # Reduce each stack step before visiting its continuation under ABI guards.
                local_rules = ("open Remote.Sequence in\n"
                               "attribute [local simp ↓] nextStep arithmeticAdd arithmeticSub in\n")
                replay = replay[:-1] + ", DSL.Checked.add, modulus]"
        elif tactic == "replay_sequence":
            replay = replay.replace(tactic, "replay_sequence_math") + " model []"
        else:
            replay = replay[:-1] + ", arithmeticAdd, arithmeticSub, arithmeticDiv, arithmeticMul, DSL.Checked.add, DSL.Checked.mul, DSL.Checked.div, quotientBound, modulus]"
        if not narrow and (failures or not logs):
            if out.round_up:
                local_rules = "attribute [local simp ↓ high] Remote.Sequence.foldRoundUp Remote.Sequence.roundUpFlow in\n"
            if any(".binary .sub" in trace for trace in hints):
                # Normalize the lifted SUB before commutative rewriting
                # moves the modulus across its left operand.
                local_rules += "attribute [local simp ↓ high] Remote.subValue in\n"
    if intermediate or any(row.get("before") for row in sends):
        # Keep the same zero tests on both sides of the CALL. Unfolding
        # (x+y = 0) only on the DSL side loses the symbolic branch fact.
        scope = "section\nattribute [-simp] Nat.add_eq_zero_iff Nat.div_eq_zero_iff\n"
    else:
        scope = ""
    end = "\nend" if scope else ""
    semantics = method_semantics(dsl, out.send_indices, replay, reads=False, split=split,
                                 local_rules=local_rules)
    certify = """apply Remote.Sequence.certify (ts := callTraces) (indices := sendIds) entries destinations wired
    rfl (by verify_sequence_paths)
  exact moveSemantics""" if out.guarded else "simp [sendIds, pick]"
    profile = "Sequence"
    if published:
        profile = "Publication"
        certify = """apply Remote.Publication.certify (peers := peers) (ts := callTraces) (indices := sendIds) entries destinations wired
    rfl (by decide +kernel)
  exact moveSemantics"""
    link = f"Remote.{profile}.Linked {'peers ' if published else ''}code router"
    if window:
        link = "Remote.Window.SendLinked code"
        certify = """apply Remote.Window.certifySend (traces := callTraces) (indices := sendIds) entries destinations wired
    rfl (by decide +kernel)
  exact moveSemantics"""
    catalog = (f"declared_errors {dsl.removeprefix('_root_.')}"
               if any("moveBase" in row for row in failures) else f"{dsl}.errors")
    errors = f"def errors : List ErrorDecl := {catalog}\n" if failures else ""
    return f"""
{scope}{errors}def sendIds : List Nat := {list(out.send_indices)}
def callTraces : List Remote.Sequence.Trace := [{", ".join(hints)}]
{semantics}theorem calls : (pick {dsl}.methods sendIds).length = sendIds.length ∧
    ∀ d ∈ pick {dsl}.methods sendIds, {link}
      (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots) slots d := by
  {certify}{end}
"""


def certificate(ns, plan, out, trust, methods=None, remotes=(), sends=(), typed=False, *, split=True, pairs=None, book=False, failures=(), native_hashes=True, published=False, window=None):
    if not out.guarded and not published:
        if pairs is None or out.remote_indices or out.send_indices or remotes or sends:
            raise ValueError("direct entry requires a local pair profile")
        typed = True  # the header checker accepts both void and acknowledged local updates
    mode = "" if out.guarded else " false"
    code = out.code
    tags = [arm[0] for arm in out.arms]
    sizes = [arm[3] for arm in out.route_arms]
    writes = list(out.action_indices)
    reads = [i for i in range(len(sizes)) if i not in writes and i not in out.remote_indices and i not in out.send_indices]
    address = book or pairs is not None or any("senderBase" in row for row in sends)
    if pairs is not None:
        import fixed_pair_certificate
        pairs = fixed_pair_certificate.select(pairs, reads, writes)
        reads = [i for i in reads if i not in pairs[0]]
        delayed = pairs[2] if len(pairs) > 2 else []
        writes = [i for i in writes if i not in pairs[1] and i not in delayed]
        if ns == fixed_source.NAMESPACE:
            typed = True
    traces = ",\n".join(lift.trace(code, out.body_pc[i]) for i in reads)
    steps = ",\n".join(lift.guarded(code, out.body_pc[i], arithmetic=True) for i in writes)
    plan = plan.copy()
    width = plan.pop("width")
    boot = constructor.creation(code, **plan)
    nodes = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc, _, _ in out.route_arms)
    dsl = "_root_." + ns
    tactics = auto_trust.Tactics(trust)
    # PairCertificate reuses Batch.Mixed.regular even when both external groups are empty.
    remote = pairs is not None or bool(out.remote_indices or out.send_indices)
    remote_proof = ""
    if remote:
        if not published or window is not None:
            remote_proof = remote_methods(dsl, out, methods, remotes, split=split, address=address, window=window is not None)
        remote_proof += call_methods(dsl, out, sends, published=published and window is None,
                                     window=window is not None, split=split, failures=failures,
                                     book=book, native_hashes=native_hashes and tactics.closed == "native_decide")
    profile = "Mixed" if remote else "Local"
    ids = " remoteIds sendIds" if remote else ""
    param = " (remoteIds := remoteIds) (sends := sendIds)" if remote else ""
    extra = " remotes calls" if remote else ""
    if typed:
        ids += " true"
        param += " (typed := true)"
    relation = "WithReply" if typed else "Agrees"
    link = "LinkedHeader" if typed else "Linked"
    collector = "certifySelectedHeaders" if typed else "certifySelected"
    peers = bool(remotes or sends) or pairs is not None or (remote and not failures)
    goal = "TotalWithPeers" if peers else "Total"
    result = ("certified.totalWithPeers" if peers else
              "certified.totalScanned (by decide +kernel)" if failures else
              "certified.total (by decide +kernel)")
    read_rows, read_layout, read_set = "infer_reads", "slots", "Local"
    projection = "verify_projection fields"
    group_modifier = ""
    update_proof = ""
    update_witness = "(by replay_updates slots with events using [Safe, fields, condition])"
    deployment = f"""theorem deployed : Timed.Verified boot code creationPlan {dsl}.init slots Safe := by
  verify_constructor_core with [condition, Surface.Narrow, fields, Surface.scalar, Surface.array] finish {tactics.arithmetic}"""
    preserve = f"""Batch.Local.stableAnd (P := Surface.Narrow fields) (Q := condition)
    (by verify_field_bounds fields with [])
    (by verify_state_invariant condition finish {tactics.arithmetic})"""
    bounds = "verify_slot_bounds slots"
    lengths = f"(by intro s; change {width} ≤ EVM.modulus; decide) (fun _ _ => rfl)"
    if writes and (address or typed):
        # Gas estimation reuses the very same local obligations.
        replay = ("""replay_address_updates slots with events using [safe_eq, condition, scalarSlots, accountBase,
    Remote.addrBound]""" if address else
                  "replay_header_updates slots with events using [Safe, fields, condition]")
        update_proof = f"""theorem localSemantics : obligations (WidthGuard.Implements
    (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots) (Eventful.{relation} events slots))
    (pick {dsl}.methods writeIds) changes := by
  {replay}
"""
        update_witness = "localSemantics"
    if address:
        if not remote:
            result = "certified.total (by rfl)"
        read_rows, read_layout, read_set = "infer_address_reads", "scalarSlots with_book accountBase", "AddressReads"
        projection = "verify_address_projection fields, slots, scalarSlots, accountBase"
        group_modifier = "noncomputable "
        deployment = f"""theorem narrow : ∀ a, condition a → Surface.Narrow fields a := by
  verify_address_narrow fields, condition
theorem safe_eq : Safe = condition := AddressReads.safe_eq narrow
"""
        if plan.get("credit") is not None:
            requirement, invariant = "condition s", "Safe"
            columns = "scalarSlots, accountBase, condition"
            if pairs is not None:
                requirement += " ∧ pairBase s = fun _ _ => 0"
                invariant = "(fun s => Safe s ∧ pairBase s = fun _ _ => 0)"
                columns += ", pairBase"
            deployment += f"""def Initial (s : {dsl}.State) := {requirement}
theorem initial : Timed.Verified boot code creationPlan {dsl}.init slots Initial := by
  verify_constructor_core with_credit scalarSlots, accountBase with [{columns}, Source.value,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    finish (first | exact AddressTail.issued (by assumption) | exact (AddressTail.issued (by assumption)).1 | rfl | (dsimp only [DSL.Fixed.singleBalance]; split <;> omega) | {tactics.arithmetic})
theorem deployed : Timed.Verified boot code creationPlan {dsl}.init slots {invariant} := by
  rw [safe_eq]
  exact initial"""
        elif pairs is not None:
            deployment += fixed_pair_certificate.deployment(dsl, tactics.arithmetic)
        else:
            deployment += f"""def Initial (s : {dsl}.State) := condition s ∧ accountBase s = fun _ => 0
theorem initial : Timed.Verified boot code creationPlan {dsl}.init scalarSlots Initial := by
  verify_constructor_core with [accountBase, condition]
    finish (first | exact Accounts.Sum.zero.1 | rfl | {tactics.arithmetic})
theorem deployed : Timed.Verified boot code creationPlan {dsl}.init slots Safe := by
  rw [safe_eq]
  exact AddressTail.deploy (fields := scalarSlots) (balances := accountBase) initial"""
        preserve = f"""by
    rw [safe_eq]
    verify_address_invariant condition finish {tactics.arithmetic}"""
        bounds = "verify_address_bounds slots, scalarSlots, accountBase"
        lengths = "(by intro s; simp [slots, scalarSlots, EVM.modulus]) (by intros; simp [slots, scalarSlots])"
    queries = f"""theorem queries : Surface.Views code router fields (pick {dsl}.methods readIds){mode} :=
  Batch.{read_set}.readSet (tags := tags) (ts := paths) entries destinations
    (by verify_read_paths) (by replay_reads) wired rfl
"""
    if window is not None:
        queries = f"""theorem partition : (readIds ++ remoteIds ++ sendIds).Perm (List.range {dsl}.methods.length) :=
  by decide +kernel
theorem getters : ∀ d ∈ pick {dsl}.methods readIds,
    Surface.View code router d (Surface.Represents fields) false ∧
    Remote.Window.Entry code (Remote.Window.exposed fields {window}) d.header := by
  have known : fields.map (fun r => r.endpoint.header) ⊆ {dsl}.methods.map Endpoint.header := by
    rw [show fields.map (fun r => r.endpoint.header) = (pick {dsl}.methods readIds).map Endpoint.header from rfl]
    exact List.map_subset _ (pick_subset _)
  have result := Remote.Window.getters (layout := fields) (ts := paths)
    (tags := pick tags readIds) (writes := {window}) entries destinations
    (by decide +kernel) (by replay_reads) (fun _ h => h) known
    (by rw [←wired, pick_map]; rfl)
  exact result
theorem queries : Surface.Views code router fields (pick {dsl}.methods readIds) false :=
  fun d h => (getters d h).1
theorem policy : Remote.Window.Policy code (Remote.Window.exposed fields {window}) :=
  Remote.Window.complete entries partition (fun d h => (getters d h).2)
    (fun d h => (remotes.2 d h).1) (fun d h => (calls.2 d h).1)
"""
        completion = f"theorem layoutProjection : Surface.Projection fields slots := by {projection}"
    elif published:
        completion = f"""theorem layoutProjection : Surface.Projection fields slots := by {projection}
theorem partition : (readIds ++ sendIds).Perm (List.range {dsl}.methods.length) := by decide +kernel"""
    elif pairs is not None:
        completion = fixed_pair_certificate.coverage(
            dsl, out, pairs, param, projection, native_hashes=native_hashes and tactics.closed == "native_decide")
    else:
        completion = f"""theorem certified : Timed.Certified boot code creationPlan {dsl}.init slots Safe router events
    {dsl}.methods groups ready :=
  Batch.{profile}.certify (layout := fields) (reads := readIds) (writes := writeIds){param}
    deployed entries (by decide +kernel) queries updates{extra} (by {projection})
    (fun _ h => h.1) {lengths}
    preserved bounded
theorem total : Timed.{goal} boot code creationPlan {dsl}.init slots Safe router
    {dsl}.methods groups ready :=
  {result}"""
    groups = ""
    if not published:
        basic = "basicGroups" if pairs is not None and ns == fixed_source.NAMESPACE else "groups"
        groups = f"""{group_modifier}def {basic} := Batch.{profile}.groups slots Safe fields readIds writeIds{ids}
def ready := Batch.Views.ready slots Safe
"""
        if basic == "basicGroups":
            groups += f"""def delayedIds : List Nat := {delayed}
{group_modifier}def groups : List (Coverage.Group {dsl}.State) :=
  ⟨delayedIds,.acknowledged (fun _ => True)⟩ :: basicGroups
"""
    update_block = "" if published else f"""{update_proof}theorem updates : (pick {dsl}.methods writeIds).length = writeIds.length ∧
    ∀ d ∈ pick {dsl}.methods writeIds, WidthGuard.{link} code router
      (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots)
      (Eventful.{relation} events slots) d{mode} :=
  IR.Auto.Update.{collector} (pre := Eventful.Ready (fun a => Words slots a ∧ Safe a) slots)
    writeIds changes entries destinations wired
    rfl (by verify_guard_paths) {update_witness}
"""
    proof = f"""import Expected
namespace Hence.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def readIds : List Nat := {reads}
def writeIds : List Nat := {writes}
def fields := {read_rows} (pick {dsl}.methods readIds) using {read_layout}
def changes : List WidthGuard.Trace := [{steps}]
def boot : Bytes := {list(boot)}
def code : Bytes := {list(code)}
{constructor.plan_decl(**plan)}
def router : Bucket.Plan := {{ {out.routing}, methods := [{nodes}], fallback := none }}
def rows : List FixedEntry.Row := router.methods.zip {sizes}
def paths : List WP.Trace := [{traces}]
def tags : List Nat := {tags}
theorem destinations : jumpdests code = {generate.jumpdests(code)} := by decide +kernel
theorem wired : {dsl}.methods.map (fun d => FixedEntry.tag d.header) = tags := by decide +kernel
theorem entries : FixedEntry.Checked code router ({dsl}.methods.map Endpoint.header) rows{mode} := by
  refine ⟨by verify_gated_router destinations, rfl, by decide +kernel, ?_, by decide +kernel⟩
  exact Batch.Views.wireSizes wired (by decide +kernel)

{runtime_checks(dsl, code, published=published)}
def Safe (s : {dsl}.State) := Surface.Narrow fields s ∧ condition s
{deployment}
{remote_proof}{groups}{queries}{update_block}theorem preserved : DSL.Fixed.Stable Safe {dsl}.methods :=
  {preserve}
theorem bounded : DSL.Fixed.Stable (FrameProof.Words slots) {dsl}.methods := by
  {bounds}
{completion}
end Hence.FixedRequest
"""
    if pairs is not None:
        # A standalone coverage check may start from prelude alone, without
        # the imports which the public delivery proposition normally adds.
        proof = ("import Hence.IR.Auto.Batch.PairCertificate\n"
                 "import Hence.IR.Auto.Remote.Replay\n"
                 "import Hence.IR.Auto.Remote.Sequence.EventReplay\n" + proof)
    if failures:
        proof = "import Hence.IR.Auto.Remote.Sequence.ErrorReplay\n" + proof
        if any("moveBase" in row for row in failures):
            # A guarded transfer can have only plain requirements, without
            # any error declaration or external call in the public spec.
            proof = "import Hence.IR.Auto.Batch.Mixed\n" + proof
    if out.round_up:
        proof = "import Hence.IR.Auto.Remote.Sequence.RoundUp\n" + proof
    if address and (writes or failures):
        if not remote:
            proof = "import Hence.IR.Auto.Remote.Replay\n" + proof
        proof = "import Hence.IR.Auto.Batch.AddressLocal\n" + proof
    elif typed:
        proof = "import Hence.IR.Auto.HeaderUpdates\n" + proof
    return boot, proof.replace("decide +kernel", tactics.closed)


def image_literals(boot, code, inline):
    # Expected owns these literals. Certificate has separate declarations, so a
    # proof for different bytes still fails to inhabit Delivery in Request.
    if inline:
        return "", f"{list(boot)} {list(code)}"
    return (f"def pinnedInit : Bytes := {list(boot)}\ndef pinnedRuntime : Bytes := {list(code)}\n",
            "pinnedInit pinnedRuntime")


def obligations(source, ns, boot, code, *, remote=False, allow_constructor_suffix=False,
                inline_images=False, archive=None):
    # Accept the previous spelling only on exact equality with a freshly
    # generated statement. Neither spelling takes Lean text from the package.
    if archive is not None and (archive / "Expected.lean").is_file():
        previous = obligations(source, ns, boot, code, remote=remote,
                               allow_constructor_suffix=allow_constructor_suffix, inline_images=True)
        data = previous[0].encode()
        with (archive / "Expected.lean").open("rb") as src:
            if src.read(len(data) + 1) == data:
                return previous

    # The local source selects the history theorem, irrespective of whether
    # the candidate package supplied its assumptions manifest.
    if pair_layout(source):
        import fixed_pair_certificate
        return fixed_pair_certificate.obligations(source, ns, boot, code, local=not remote,
                                                  inline_images=inline_images,
                                                  allow_constructor_suffix=allow_constructor_suffix)
    # The trusted proposition pins the opt-in separately from the compiler's
    # proposed plan. Exact packages retain their original obligation and bytes.
    mode = "    p.allowSuffix = true ∧\n" if allow_constructor_suffix else ""
    witness = " rfl," if allow_constructor_suffix else ""
    dsl = "_root_." + ns
    goal = "TotalWithPeers" if remote else "Total"
    imports = ("".join(f"import Hence.{m}\n" for m in MIXED)
               if remote or re.search(r"\berror\b", source) else "")
    declarations, images = image_literals(boot, code, inline_images)
    runtime = str(list(code)) if inline_images else "pinnedRuntime"
    abi_json = abi_expression(ns) if re.search(r"\berror\b", source) else "abi.json"
    expected = imports + source + f"""
namespace Hence.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
{declarations}def Delivery : Prop :=
  ∃ p inv router gs ready,
    Timed.Certified {images} p {dsl}.init slots inv router events
      {dsl}.methods gs ready ∧
    Timed.{goal} {images} p {dsl}.init slots inv router
      {dsl}.methods gs ready ∧
    Timed.FixedNetwork.Deployments {images} p {dsl}.init slots inv router
      {dsl}.methods gs ready ∧
    FixedEntry.Interactions {runtime} ({dsl}.methods.map Endpoint.header) ∧
    FixedEntry.TailIndependent {runtime} ({dsl}.methods.map Endpoint.header) ∧
    Timed.Framed {runtime} slots ready {dsl}.methods ∧
{mode}    (∀ s, inv s → condition s) ∧
    (∀ a s, ready a s → condition a)
#eval IO.println ("ABI " ++ {abi_json}.compress)
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem delivered : Delivery :=
  ⟨_, _, _, _, _, FixedRequest.certified, FixedRequest.total,
    IR.Auto.Batch.Timed.FixedNetwork.deployments FixedRequest.certified,
    FixedRequest.interactions, FixedRequest.tails, FixedRequest.certified.frame,{witness}
    fun _ h => h.2, fun _ _ h => h.2.2.2⟩
#print axioms delivered
end Hence.Request
"""
    return expected, binding


def replay(files, trust, folder=None, *, inventory=None):
    if folder is None:
        with TemporaryDirectory() as tmp:
            return replay(files, trust, Path(tmp), inventory=inventory)
    return auto_trust.check(files, folder, files["Expected.lean"], files["Request.lean"],
                            trust, ("FixedRequest",), inventory=inventory)


def workers():
    """Bound simultaneous Lean replays, each of which can run two processes."""
    try:
        cpus = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else (os.cpu_count() or 1)
        ram = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
        # Small Linux containers may report all the host's physical memory.
        limit = Path("/sys/fs/cgroup/memory.max")
        if limit.is_file():
            bound = limit.read_text().strip()
            if bound != "max":
                ram = min(ram, int(bound))
        gib = ram // 2**30
    except (AttributeError, ValueError, OSError):
        return 1
    if cpus >= 12 and gib >= 24:
        return 3
    return 2 if cpus >= 4 and gib >= 12 else 1


def shared_modules(program):
    profiles = set(re.findall(r"(?m)^\s*import\s+Hence\.DSL\.Fixed\.(Ramp|Arithmetic)(?=\s|$)", program))
    if not profiles:
        return ()
    if len(profiles) != 1:
        raise ValueError("Select either the Ramp or Arithmetic profile")
    import fixed_shared
    modules = fixed_shared.ARITHMETIC_MODULES if "Arithmetic" in profiles else fixed_shared.MODULES
    return tuple(m.removeprefix("Hence.") for m in modules)


def build_modules(*extra, gas=False):
    # One Lake invocation per batch. Never reuse readiness between commands.
    if gas:
        import fixed_gas
        arithmetic = "DSL.Fixed.Arithmetic" in extra
        extra = (*extra, *fixed_gas.modules("DSL.Fixed.Ramp" in extra or arithmetic, arithmetic))
    local = ("IR.Auto.Batch.AddressMoves", "IR.Auto.Batch.AddressLocal") if "IR.Auto.Batch.AddressReplay" in extra else ()
    if "IR.Auto.Batch.PairLayout" in extra:
        local += ("IR.Auto.Batch.LocalSeries", "IR.Auto.Batch.Reentry")
    if local:
        local += ("IR.Auto.Remote.Replay",)
    modules = dict.fromkeys(("IR.Auto.InferRemote", "IR.Auto.InferSends", "IR.Auto.HeaderUpdates", *local,
                             "DSL.Fixed.CheckedMax", "IR.Auto.Remote.Sequence.RoundUp",
                             "IR.Auto.Remote.Sequence.ErrorReplay", *MODULES, *extra))
    fixed._lake("build", *("Hence." + m for m in modules))


def validate(action, path, directory, trust):
    if path.suffix != ".lean" or "." in path.stem:
        raise ValueError("fixed requires trusted Namespace.lean source")
    if trust is not None and trust not in auto_trust.POLICIES:
        raise ValueError("unsupported proof policy")
    if action not in ("explain", "verify", "build"):
        raise ValueError("unknown action")
    if action == "build" and directory.exists() and any(directory.iterdir()):
        raise FileExistsError("output folder must be empty")


def render_operand(x):
    key, i = x
    if key in ("caller", "time"):
        return key
    return str(i) if key == "lit" else f"{key}{i}"


def explain_checks(tests, index=0):
    operators = {"add": "+", "sub": "-", "div": "/", "mul": "*", "eq": "=", "lt": "<", "le": "≤"}

    for op, a, b in tests:
        expr = f"{render_operand(a)} {operators[op]} {render_operand(b)}"
        if op in fixed_updates.ARITHMETIC:
            print(f"    temp{index} = checked ({expr})")
            index += 1
        else:
            print(f"    require {expr}")
    return index


def _suffix_hint(boot):
    """PUSH2 <required> CODESIZE LT. Never a substitute for image and proof replay."""
    return boot[:1] == b"\x61" and boot[3:5] == b"\x38\x10"


def call_rows(path):
    import fixed_pair_scope
    try:
        return fixed_pair_scope.read(path)
    except ValueError as exc:
        raise ValueError(str(exc).replace("--pair-scope", "--call-history")) from exc


def selector_counts(rows):
    """Count right-padded selectors at the routing boundary, including reverts."""
    from collections import Counter
    return dict(Counter("0x" + data[:4].ljust(4, b"\0").hex() for _, _, data in rows))


def call_counts(path):
    return selector_counts(call_rows(path))


def runtime_checks(dsl, code, entries="entries", closed="decide +kernel", endpoint="Endpoint.header", *, published=False):
    """Replay every checked ABI body, including code shared by multiple endpoints."""
    tails = f"""theorem tails : FixedEntry.TailIndependent code ({dsl}.methods.map {endpoint}) :=
  {entries}.tails (fuel := {max(64, len(code)*2)}) (by {closed})
"""
    if published:
        return tails
    return tails + f"""
theorem interactions : FixedEntry.Interactions code ({dsl}.methods.map {endpoint}) :=
  {entries}.interactions (fuel := {max(64, len(code)*2)}) (by {closed})
"""


def guarded_layout(opts):
    # Both searches assume the dispatcher starts at byte zero.
    return {k: v for k, v in opts.items() if k not in ("packed_entry", "stack_windows")} | {"guarded": True}


def automatic_layout(*, paired, remote, require_guard, guided):
    """Choose by inferred external calls, never by the forecast or the contract name."""
    from fixed_project import automatic_profiles
    local = paired and not remote
    opts = automatic_profiles(guided, latest=True, paired_client=paired and remote)["providers" if local else "client"]
    return guarded_layout(opts) if local and require_guard else opts


def indexed_finite(updates):
    return any(row["tests"] and row["tests"][0][0] == "subFinite" and fixed_updates.indexed_log(row)
               for row in updates.rows.values())


@dataclass(frozen=True)
class Proposal:
    """One local elaboration shared by inference and compilation within a build."""
    namespace: str
    source: str
    result: tuple

    def load(self, source, namespace):
        if (namespace, source) != (self.namespace, self.source):
            raise ValueError("client source changed after flow inference")
        return deepcopy(self.result)


def explain_plan(namespace, result, *, address, pairs):
    plan, getters, updates, methods, _, remotes, _, calls = result
    suffix = " scalar words and one address table" if address else " storage words"
    if pairs:
        suffix += " and one pair table"
    print(f"Fixed {namespace}, {plan['width']}{suffix}")
    for row in getters.rows:
        if row.name in getattr(getters, "pairs", ()):
            print(f"  {row.name} 0x{methods[row.name][0]:08x} pair(address,address) uint256")
            continue
        print(f"  {row.name} 0x{methods[row.name][0]:08x} slot {row.slot} "
              f"{row.kind}" + ("" if row.count is None else f"[{row.count}]"))
    for name, row in updates.rows.items():
        transfer = "senderBase" in row or "moveBase" in row
        effect = "checked balance transfer" if transfer else f"{len(row['writes'])} writes"
        if "pairBase" in row:
            effect = "checked delegated transfer" if row["tests"] else "pair assignment"
        print(f"  {name} 0x{methods[name][0]:08x} {effect}, "
              f"{len(row['logs'])} events")
    for r in remotes:
        dest = "return" if r["output"] is None else f"slot {r['output']}"
        depth = 0
        for step in fixed_remote.steps([r]):
            if "result" in r:
                depth = explain_checks(step.get("before", []), depth)
                dest = f"temp{depth}"
                depth += 1
            print(f"  {r['name']} 0x{methods[r['name']][0]:08x} STATICCALL slot {step['target']} "
                  f"{step['method']} 0x{step['tag']:08x}({', '.join(step['args'])}) → {dest}")
        if "result" in r:
            explain_checks(r.get("after", []), depth)
            print("    return", render_operand(r["result"]))
        print("    callback policy", "read-only entry snapshot" if methods[r["name"]][2]
              else "transient guard through commit")
    for call in calls:
        depth = 0
        if call.get("before"):
            print(f"  {call['name']} before CALL")
            depth = explain_checks(call["before"])
        for i, step in enumerate((call, *call.get("following", []))):
            if i and step.get("before"):
                depth = explain_checks(step["before"], depth)
            kind, result = ("STATICCALL", "uint256") if i in call.get("reads", []) else ("CALL", "strict true")
            if kind == "STATICCALL":
                result = f"temp{depth} : {result}"
                depth += 1
            print(f"  {call['name']} 0x{methods[call['name']][0]:08x} {kind} slot {step['target']} "
                  f"{step['signature']} 0x{step['tag']:08x}({', '.join(step['args'])}) → {result}")
        if effect := call.get("effect"):
            explain_checks(effect["tests"], depth)
            print(f"    after success: {len(effect['writes'])} writes, {len(effect['logs'])} events")
        print("    callback policy transient guard through commit")


def generate_package(action, path, directory, trust, program, *, mixed_built=False, proposal=None,
                     expected_calls=None, call_weights=None, allow_constructor_suffix=False, workload=None,
                     zero_transfer_percent=0, guarded=True, mixed_jumps=False, compact_debits=False,
                     fuse_widths=False, compact_indexed=False, share_payments=False, compact_pairs=False,
                     place_methods=False, call_history=None, share_reads=False, retire_formula=False,
                     place_getters=False, borrow_targets=False, minimax_dispatch=False, compact_sequences=False,
                     early_topic=False, price_headers=False, guard_args=False, size_keys=False, packed_entry=False,
                     stack_windows=False, sized_entry=False, skip_unlimited=False, invert_max=False,
                     optimize=False, require_guard=False, allowance_history=(), inline_images=False,
                     automatic_provider=False, direct_runtime=None, early_allowance=False, late_windows=True):
    """Generate from the pinned local source. Never elaborate code from the package."""
    if allow_constructor_suffix and action != "build":
        raise ValueError("constructor mode can only be selected when building a Fixed package")
    if action in ("verify", "renew"):
        try:
            allow_constructor_suffix = _suffix_hint(_image(directory, "creation"))
        except ValueError:
            raise ValueError("creation.hex differs from local compilation") from None
    source = _prelude(path.stem, program)
    paired = pair_layout(program)
    if type(optimize) is not bool or (optimize and (action != "build" or shared_modules(program))):
        raise ValueError("--optimize applies to Fixed builds without shared arithmetic")
    if type(invert_max) is not bool or (invert_max and action != "build"):
        raise ValueError("invert_max is a boolean build hint")
    if size_keys and (action != "build" or not paired):
        raise ValueError("sizeKeys applies to Fixed builds with pair storage")
    if skip_unlimited and (action != "build" or not paired):
        raise ValueError("--skip-unlimited applies to Fixed builds with pair storage")
    if sized_entry and (action != "build" or shared_modules(program)):
        raise ValueError("sizedEntry applies to Fixed builds without shared arithmetic")
    if guard_args and (action != "build" or shared_modules(program)):
        raise ValueError("guardArgs applies to Fixed builds without shared arithmetic")
    if price_headers and (action != "build" or shared_modules(program)):
        raise ValueError("priceHeaders applies to Fixed builds without shared arithmetic")
    if early_topic and (action != "build" or shared_modules(program)):
        raise ValueError("earlyTopic applies to Fixed builds without shared arithmetic")
    if compact_sequences and (action != "build" or shared_modules(program)):
        raise ValueError("compactSequences applies to Fixed builds without shared arithmetic")
    if minimax_dispatch and (action != "build" or shared_modules(program)):
        raise ValueError("minimaxDispatch applies to Fixed builds without shared arithmetic")
    if share_reads and (action != "build" or shared_modules(program)):
        raise ValueError("shareReads applies to Fixed builds without shared arithmetic")
    if share_payments and (action != "build" or shared_modules(program)):
        raise ValueError("--share-payments applies to Fixed builds without shared arithmetic")
    if call_history is not None:
        if action != "build" or shared_modules(program):
            raise ValueError("--call-history applies to Fixed builds without shared arithmetic")
        if call_weights is not None:
            raise ValueError("choose either --call-weight or --call-history")
    if place_methods and (action != "build" or shared_modules(program)):
        raise ValueError("--place-methods applies to Fixed builds without shared arithmetic")
    if compact_pairs and (action != "build" or not paired):
        raise ValueError("--compact-pairs applies to Fixed builds with pair storage")
    if compact_indexed and (action != "build" or shared_modules(program)):
        raise ValueError("--compact-indexed applies to Fixed builds without shared arithmetic")
    if fuse_widths and (action != "build" or shared_modules(program)):
        raise ValueError("--fuse-widths applies to Fixed builds without shared arithmetic")
    if compact_debits and (action != "build" or shared_modules(program)):
        raise ValueError("--compact-debits applies to Fixed builds without shared arithmetic")
    if mixed_jumps and (action != "build" or shared_modules(program)):
        raise ValueError("--mixed-jumps applies to Fixed builds without shared arithmetic")
    if type(guarded) is not bool or (not guarded and (not paired or action != "build")):
        raise ValueError("direct entry can only be selected when building a local pair package")
    if shared := shared_modules(program):
        if paired:
            raise ValueError("shared arithmetic does not support pair storage")
        import fixed_shared
        return fixed_shared.package(action, path, directory, trust, source, inline_images=inline_images,
                                    arithmetic="DSL.Fixed.Arithmetic" in shared,
                                    allow_constructor_suffix=allow_constructor_suffix,
                                    expected_calls=expected_calls, call_weights=call_weights)
    get_plan = proposal.load if proposal is not None else propose
    result = get_plan(source, path.stem)
    plan, getters, updates, methods, abi, remotes, sends, calls = result
    if workload is not None:
        stats = workload(methods)
        expected_calls = stats["expected_calls"]
        call_weights = stats["call_weights"]
        zero_transfer_percent = stats["zero_transfer_percent"]
    if call_history is not None:
        names = {f"0x{tag:08x}": name for name, (tag, _, _) in methods.items()}
        if not isinstance(call_history, dict):
            allowance_history = ((0, *request) for request in call_history)
            call_history = selector_counts(call_history)
        call_weights = {names.get(key, key): value for key, value in call_history.items()}
    if action == "explain":
        explain_plan(path.stem, result, address=bool(address_modules(program)), pairs=paired)
        return
    if paired:
        import fixed_pair_certificate
    failures = tuple(r for r in updates.rows.values() if fixed_updates.needs_sequence(r))
    failures += tuple(dict(r, logs=r.get("effect", {}).get("logs", [])) for r in sends if r.get("errors"))
    remote = bool(remotes or sends)
    if (remote or paired or failures) and not mixed_built:
        # Never request an exclusive Lake build from a prebuilt replay worker.
        extra = ("IR.Auto.Batch.PairHistory",) if paired else ()
        if failures:
            extra += ("IR.Auto.Remote.Sequence.ErrorReplay",)
        fixed._lake("build", "Hence.IR.Auto.Remote.Sequence.RoundUp",
                    *("Hence." + m for m in (*MIXED, *extra)))
    plan = dict(plan, allow_suffix=allow_constructor_suffix)
    reads = list(fixed_remote.plans(remotes))
    # Publication adds a separate delivery goal before comparing the complete
    # package. Recover its direct layout from the candidate bytes during replay.
    match_code = direct_runtime
    if direct_runtime is not None and (not paired or remote or action != "build"
                                       or optimize or not fixed_pair_certificate.direct(direct_runtime)):
        raise ValueError("expected a local pair runtime with direct entry")
    if action in ("verify", "renew") and (paired or updates.rows or sends or fixed_dispatch.supported(len(methods))):
        try:
            match_code = _image(directory, "runtime")
        except ValueError:
            raise ValueError("runtime.hex differs from local compilation") from None
    if paired and match_code is not None and not remote:
        guarded = not fixed_pair_certificate.direct(match_code)
    layout = dict(guarded=guarded, mixed_jumps=mixed_jumps, compact_debits=compact_debits,
                  share_payments=share_payments, fuse_widths=fuse_widths, compact_indexed=compact_indexed,
                  compact_pairs=compact_pairs, place_methods=place_methods, share_reads=share_reads,
                  retire_formula=retire_formula, place_getters=place_getters,
                  borrow_targets=borrow_targets, minimax_dispatch=minimax_dispatch,
                  compact_sequences=compact_sequences, early_topic=early_topic,
                  price_headers=price_headers, guard_args=guard_args, size_keys=size_keys,
                  packed_entry=packed_entry, stack_windows=stack_windows, sized_entry=sized_entry,
                  skip_unlimited=skip_unlimited, invert_max=invert_max, early_allowance=early_allowance)
    book_build = action == "build" and fixed_source.profile(program)
    cold = book_build and optimize and expected_calls is None and call_weights is None
    if optimize:
        guided = expected_calls is not None or call_weights is not None
        options = automatic_layout(paired=paired, remote=remote,
                                   require_guard=require_guard or bool(failures), guided=guided)
        expected_calls = options.pop("expected_calls", expected_calls)
        layout.update(options)
    if automatic_provider and failures and not layout["guarded"]:
        layout = guarded_layout(layout)
    if layout["invert_max"]:
        layout["invert_max"] = indexed_finite(updates)
        if (layout["invert_max"] and layout["compact_indexed"] and layout["compact_debits"]
                and not skip_unlimited and allowance_history):
            layout["allowance_mix"] = fixed_updates.allowance_mix(updates.rows, methods, allowance_history)
    out = fixed_update_image.compile_runtime(updates, getters=getters, methods=methods,
                                             order=list(methods), remotes=reads, sends=sends,
                                             expected_calls=expected_calls, match_code=match_code,
                                             creation_plan=plan, call_weights=call_weights,
                                             zero_transfer_percent=zero_transfer_percent,
                                             late_windows=late_windows,
                                             reuse_amount=book_build and optimize and match_code is None,
                                             sink_static=cold or (book_build and bool(call_weights)), **layout)
    groups = None
    if paired:
        groups = fixed_pair_certificate.indices(methods, getters, updates,
                                                out if fixed_source.profile(program) else None)
    if call_weights is not None:
        count = expected_calls if expected_calls is not None else sum(call_weights.values())
        print(f"Fixed dispatch {out.encoding} ({out.mode}), {count} expected calls "
              f"with method weights {call_weights}")
    elif cold:
        print(f"Fixed dispatch {out.encoding} ({out.mode}), automatic cold-start pricing")
    elif expected_calls is not None:
        if fixed_dispatch.supported(len(methods)):
            print(f"Fixed dispatch {out.encoding} ({out.mode}), {expected_calls} expected calls "
                  f"uniformly distributed over {len(methods)} methods")
        else:
            print(f"Ignoring --expected-calls for {len(methods)} methods (supported range 1–64)")
    typed = any(r.get("ack") for r in updates.rows.values())
    args = path.stem, plan, out, trust, methods, remotes, sends, typed
    # Only the legacy scalar and single-table profiles had inline packages.
    boot, proof = certificate(*args, split=paired or action != "renew", pairs=groups,
                              book=bool(address_modules(program)), failures=failures)
    code = out.code
    expected, binding = obligations(source, path.stem, boot, code, remote=remote, inline_images=inline_images,
                                    archive=directory if action in ("renew", "verify") else None,
                                    allow_constructor_suffix=allow_constructor_suffix)
    files = {"creation.hex": boot.hex()+"\n", "runtime.hex": code.hex()+"\n",
             "abi.json": json.dumps(abi, indent=2)+"\n", "Certificate.lean": proof,
             "Expected.lean": expected, "Request.lean": binding}
    if remote or paired:
        if paired:
            assumptions = fixed_pair_certificate.assumptions(remote)
            print("Pair histories require separated storage keys (LP.Separate) and a scope covering "
                  "the accessed pairs (PairHistory.Covers).")
        else:
            assumptions = {"profile": "abi-only", "totality": "Timed.TotalWithPeers",
                           "requires": "Coverage.SupportedSeries"}
        assumptions["staticcalls"] = remotes
        if sends:
            assumptions["calls"] = calls
            assumptions["acknowledgement"] = "true-only"
            if any(c.get("reads") for c in calls):
                assumptions["sequenceReads"] = "reads indexes STATICCALL steps from zero, each returns one uint256"
        files["assumptions.json"] = json.dumps(assumptions, indent=2, sort_keys=True)+"\n"
        if remote:
            print("ABI only. Execution requires supported child frames (Coverage.SupportedSeries).")
    if action == "verify" or (paired and action == "renew"):
        if failures or (remote and not paired):
            supplied = (directory / "Certificate.lean").read_bytes()
            if failures and trust is not None and supplied != proof.encode():
                # Older trusted packages kept closed ABI hashes in the kernel.
                # Reconstruct the entire tactic from local inputs before replay.
                _, previous = certificate(*args, pairs=groups, book=bool(address_modules(program)),
                                          failures=failures, native_hashes=False)
                if supplied == previous.encode():
                    files["Certificate.lean"] = previous
            if remote and not paired and supplied != files["Certificate.lean"].encode():
                _, legacy = certificate(*args, split=False, book=bool(address_modules(program)),
                                        failures=failures, native_hashes=False)
                files["Certificate.lean"] = legacy if supplied == legacy.encode() else inline_semantics(legacy)
        for name, data in files.items():
            target = directory / name
            if (paired and not target.is_file()) or target.read_bytes() != data.encode():
                raise ValueError(f"{name} differs from local compilation")
    return files


def finish(action, path, directory, trust, files, report):
    if report is not None:
        files = files | {"trust.json": json.dumps(report, sort_keys=True, indent=2)+"\n"}
    if action == "verify":
        if {f.name for f in directory.iterdir()} != set(files):
            raise ValueError("unexpected or missing package files")
        for name, data in files.items():
            if (directory / name).read_bytes() != data.encode():
                raise ValueError(f"{name} differs from replay")
    else:
        directory.mkdir(exist_ok=True, parents=True)
        if any(directory.iterdir()):
            raise FileExistsError("output folder must be empty")
        for name, data in files.items():
            with (directory / name).open("x") as f:
                f.write(data)
    count = sum(e.get("type") == "function" for e in json.loads(files["abi.json"]))
    boot, code = (bytes.fromhex(files[key+".hex"]) for key in ("creation", "runtime"))
    mode = "allow suffix" if _suffix_hint(boot) else "exact length"
    print(f"{path.stem} constructor arguments: {mode}")
    print(f"{path.stem} {count} methods, creation {len(boot)}, runtime {len(code)} bytes, "
          f"trust {trust or 'kernel'}")
    return files


def _image(directory, key):
    with (directory / f"{key}.hex").open("rb") as src:
        # Limit speculative work even for invalid or oversized packages.
        data = src.read(2 * 49152 + 2)
    if len(data) > 2 * 49152 + 1:
        raise ValueError("oversized bytecode")
    return bytes.fromhex(data.decode("ascii"))


def _verify(path, directory, trust, program, *, gas=False, requests=None):
    """Overlap reconstructing the image and elaborating its independent goal.

    Only literal bytes, the constructor mode and the choice of totality are speculative.
    The locally generated obligation must match before any proof is consumed.
    """
    try:
        boot, code = _image(directory, "creation"), _image(directory, "runtime")
    except (OSError, ValueError):
        return None  # use the normal mismatch diagnostics
    manifest = directory / "assumptions.json"
    remote = manifest.is_file()
    if remote and pair_layout(program):
        # Speculative only. regenerate() below must reproduce the precise
        # manifest, obligation and proof from the locally elaborated DSL.
        try:
            remote = json.loads(manifest.read_text())["profile"] != "local"
        except (OSError, ValueError, KeyError, TypeError):
            return None
    extra = ("IR.Auto.Batch.PairHistory",) if pair_layout(program) else ()
    build_modules(*(MIXED if remote or extra or re.search(r"\berror\b", program) else ()), *extra, *shared_modules(program),
                  *address_modules(program), gas=gas)
    expected, binding = obligations(_prelude(path.stem, program), path.stem, boot, code,
                                    remote=remote, allow_constructor_suffix=_suffix_hint(boot), archive=directory)

    def regenerate():
        files = generate_package("verify", path, directory, trust, program, mixed_built=True)
        if files["Expected.lean"] != expected or files["Request.lean"] != binding:
            raise ValueError("candidate differs from local compilation")
        return files

    with ReplayPool(max_workers=1) as worker, TemporaryDirectory() as tmp:
        pending = worker.submit(regenerate)
        inventory = "book" if fixed_source.profile(program) else None
        report = auto_trust.check(pending, Path(tmp), expected, binding, trust, ("FixedRequest",),
                                  inventory=inventory)
        return _deliver("verify", path, directory, trust, pending.result(), report, Path(tmp), gas, program,
                        requests=requests)


def _deliver(action, path, directory, trust, files, report, folder, gas, program, *, requests=None):
    if gas:
        if pair_layout(program):
            import fixed_pair_certificate
            if fixed_pair_certificate.direct(bytes.fromhex(files["runtime.hex"])):
                raise ValueError("--gas does not yet support --direct-entry")
        import fixed_gas
        prices = fixed_gas.evaluate(folder, path.stem, files, report, shared=bool(shared_modules(program)),
                                    requests=requests)
    result = finish(action, path, directory, trust, files, report)
    if gas:
        response = dict(gas=prices, trust=report or {"policy": "kernel"})
        if _suffix_hint(bytes.fromhex(files["creation.hex"])):
            response["allowConstructorSuffix"] = True
        print(json.dumps(response, sort_keys=True))
    return result


def join(inputs, trust, out, modules, replay_joint, *, before_publish=None, direct_providers=False):
    """Run standalone and joint checks over the same regenerated inputs."""
    auto_trust.check_output(out, trust)
    for path, directory in inputs:
        validate("verify", path, directory, trust)
    # Pin each source once. Only regenerated, byte-matched files enter the
    # replays. The standalone and namespaced obligations remain independent.
    programs = [path.read_text() for path, _ in inputs]
    dependencies = modules(programs) if callable(modules) else modules
    build_modules(*MIXED, *dependencies, *(m for program in programs for m in address_modules(program)),
                  *(m for program in programs for m in shared_modules(program)))
    with ReplayPool(max_workers=workers()) as pool:
        packages = [pool.submit(generate_package, "verify", path, directory, trust,
                                program, mixed_built=True)
                    for (path, directory), program in zip(inputs, programs, strict=True)]
        items = [(program, path.stem, future.result())
                 for (path, _), program, future in zip(inputs, programs, packages, strict=True)]
        # Only the mixed-pair linker proves gate freedom through client
        # activation and every intervening provider visit. Other callers,
        # including upgrades, still require checked busy branches throughout.
        import fixed_pair_certificate
        for i, (program, name, files) in enumerate(items):
            if direct_providers and i:
                continue
            if pair_layout(program) and fixed_pair_certificate.direct(bytes.fromhex(files["runtime.hex"])):
                raise ValueError(f"{name}: --direct-entry requires a local --peer provider in a "
                                 "mixed-table link and is unavailable for upgrades")
        linked = pool.submit(replay_joint, items, trust)
        checks = [pool.submit(replay, files, trust) for _, _, files in items]
        reports = [task.result() for task in checks]
        proof, report = linked.result()
    # Never publish a joint certificate if any original receipt fails, or
    # package bytes (including the trust report) changed during verification.
    for (path, directory), (_, _, files), audit in zip(inputs, items, reports, strict=True):
        finish("verify", path, directory, trust, files, audit)
    if before_publish:
        before_publish()
    auto_trust.publish(out, proof, report)
    return items


def run(action, path, directory, trust=None, *, expected_calls=None, call_weights=None, gas=False, requests=None,
        allow_constructor_suffix=False, zero_transfer_percent=0, guarded=True, mixed_jumps=False, compact_debits=False,
        fuse_widths=False, compact_indexed=False, share_payments=False, compact_pairs=False, place_methods=False, call_history=None,
        skip_unlimited=False, invert_max=False, optimize=False):
    validate(action, path, directory, trust)
    if action != "build" and (optimize or invert_max):
        raise ValueError("optimization hints can only be selected when building a Fixed package")
    if not guarded and gas:
        raise ValueError("--gas does not yet support --direct-entry")
    if not guarded and action != "build":
        raise ValueError("direct entry can only be selected when building a local pair package")
    if allow_constructor_suffix and action != "build":
        raise ValueError("constructor mode can only be selected when building a Fixed package")
    program = path.read_text()
    if requests is not None:
        if action not in ("build", "verify") or not gas or trust != "native":
            raise ValueError("--requests requires Fixed build or verify with --gas --trust native")
        if shared_modules(program):
            raise ValueError("--requests does not support shared kernels")
    if action == "verify" and workers() >= 2:
        verified = _verify(path, directory, trust, program, gas=gas, requests=requests)
        if verified is not None:
            return verified
    build_modules(*shared_modules(program), *address_modules(program), gas=gas)
    files = generate_package(action, path, directory, trust, program, expected_calls=expected_calls,
                             call_weights=call_weights, call_history=call_history,
                             allow_constructor_suffix=allow_constructor_suffix,
                             zero_transfer_percent=zero_transfer_percent, guarded=guarded,
                             mixed_jumps=mixed_jumps, compact_debits=compact_debits,
                             share_payments=share_payments, fuse_widths=fuse_widths, compact_indexed=compact_indexed,
                             compact_pairs=compact_pairs, place_methods=place_methods, skip_unlimited=skip_unlimited,
                             invert_max=invert_max, optimize=optimize, require_guard=gas)
    if action != "explain":
        with TemporaryDirectory() as tmp:
            inventory = "book" if fixed_source.profile(program) else None
            report = replay(files, trust, Path(tmp), inventory=inventory)
            return _deliver(action, path, directory, trust, files, report, Path(tmp), gas, program,
                            requests=requests)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["build", "verify"])
    parser.add_argument("source", type=Path, help="local trusted Lean source")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--trust", choices=auto_trust.POLICIES)
    args = parser.parse_args()
    run(args.action, args.source, args.directory, args.trust)
