"""Compile a trusted local Fixed contract. Treat exported files solely as data."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import auto_trust

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend import constructor, fixed, fixed_update_image, fixed_updates, generate, lift

MODULES = ("Automation.Solver", "IR.Auto.Batch.Local", "IR.Auto.Batch.Invariant",
           "IR.Auto.InferUpdates", "IR.Auto.Batch.Layout", "DSL.Fixed.Json",
           "DSL.Fixed.Contract", "IR.Auto.Batch.Infer")


def prelude(path):
    ns = path.stem
    fixed.validate_names(ns)
    imports = "".join(f"import FormalEVM.{m}\n" for m in MODULES)
    return imports + path.read_text() + declarations(ns)


def interface(ns):
    return f"""def condition : _root_.{ns}.State → Prop := declared_invariant {ns}
def events : List Event := declared_events {ns}
def abi : Interface := ⟨_root_.{ns}.init.inputs, _root_.{ns}.methods.map Endpoint.header, events⟩
"""


def declarations(ns):
    return f"""

namespace FormalEVM.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def slots := flat_slots _root_.{ns}.State
{interface(ns)}end FormalEVM.FixedRequest
"""


def propose(source, ns):
    helpers = "\n".join("section\n" + "\n".join(
        line for line in path.read_text().splitlines() if not line.startswith("import "))
        + "\nend\n" for path in (fixed.CONSTRUCTOR, fixed.DRIVER, fixed.GETTERS, fixed_updates.DRIVER))
    request = source + helpers + f"""
namespace FormalEVM.FixedRequest
def fields := infer_reads (_root_.{ns}.methods.filter fun d => d.header.view) using slots
def plans := infer_updates (_root_.{ns}.methods.filter fun d => !d.header.view) using slots
#eval IR.Auto.Batch.Timed.printPlan _root_.{ns}.init slots
#eval IR.Auto.Surface.getters fields
#eval IR.Auto.Update.exportPlans plans
#eval abi.catalogue
#eval IO.println abi.json.compress
#eval IO.println (Lean.toJson (abi.methods.map DSL.Fixed.Header.name)).compress
end FormalEVM.FixedRequest
"""
    out = fixed._lake("env", "lean", "--stdin", source=request)
    plan, reads, actions, rows, abi, names = map(json.loads, out.splitlines()[-6:])
    methods, _ = fixed.catalogue(rows)
    if not methods:
        raise ValueError("expected a nonempty Fixed API")
    return (plan, fixed.Getters.parse(reads), fixed_updates.Updates(actions),
            {name: methods[name] for name in names}, abi)


def certificate(ns, plan, out, trust):
    code, mode = out.code, out.mode
    targets = {tag: pc for tag, pc, _, _ in out.arms}
    sizes = [arm[3] for arm in out.arms]
    writes = list(out.action_indices)
    reads = [i for i in range(len(sizes)) if i not in writes]
    traces = ",\n".join(lift.trace(code, out.body_pc[i]) for i in reads)
    steps = ",\n".join(lift.guarded(code, out.body_pc[i], arithmetic=True) for i in writes)
    plan = plan.copy()
    width = plan.pop("width")
    boot = constructor.creation(code, **plan)
    nodes = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc in targets.items())
    route = ".divisor " + str(mode) if isinstance(mode, int) else "." + mode
    dsl = "_root_." + ns
    tactics = auto_trust.Tactics(trust)
    proof = f"""import Expected
namespace FormalEVM.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def readIds : List Nat := {reads}
def writeIds : List Nat := {writes}
def fields := infer_reads (pick {dsl}.methods readIds) using slots
def changes : List WidthGuard.Trace := [{steps}]
def boot : Bytes := {list(boot)}
def code : Bytes := {list(code)}
{constructor.plan_decl(**plan)}
def router : Bucket.Plan := {{ mode := {route}, methods := [{nodes}], fallback := none }}
def rows : List FixedEntry.Row := router.methods.zip {sizes}
def paths : List WP.Trace := [{traces}]
def tags : List Nat := {list(targets)}
theorem destinations : jumpdests code = {generate.jumpdests(code)} := by decide +kernel
theorem wired : {dsl}.methods.map (fun d => FixedEntry.tag d.header) = tags := by decide +kernel
theorem entries : FixedEntry.Checked code router ({dsl}.methods.map Endpoint.header) rows := by
  refine ⟨by verify_gated_router destinations, rfl, by decide +kernel, ?_, by decide +kernel⟩
  exact Batch.Views.wireSizes wired (by decide +kernel)

def Safe (s : {dsl}.State) := Surface.Narrow fields s ∧ condition s
theorem deployed : Timed.Verified boot code creationPlan {dsl}.init slots Safe := by
  verify_constructor_core with [condition, Surface.Narrow, fields, Surface.scalar, Surface.array] finish {tactics.arithmetic}
def groups := Batch.Local.groups slots Safe fields readIds writeIds
def ready := Batch.Views.ready slots Safe
theorem queries : Surface.Views code router fields (pick {dsl}.methods readIds) :=
  Batch.Local.readSet (tags := tags) (ts := paths) entries destinations
    (by verify_read_paths) (by replay_reads) wired rfl
theorem updates : (pick {dsl}.methods writeIds).length = writeIds.length ∧
    ∀ d ∈ pick {dsl}.methods writeIds, WidthGuard.Linked code router
      (Eventful.Ready (fun a => Words slots a ∧ Safe a) slots)
      (Eventful.Agrees events slots) d :=
  IR.Auto.Update.certifySelected (pre := Eventful.Ready (fun a => Words slots a ∧ Safe a) slots)
    writeIds changes entries destinations wired
    rfl (by verify_guard_paths) (by replay_updates slots with events using [Safe, fields, condition])
theorem preserved : DSL.Fixed.Stable Safe {dsl}.methods :=
  Batch.Local.stableAnd (P := Surface.Narrow fields) (Q := condition)
    (by verify_field_bounds fields with [])
    (by verify_state_invariant condition finish {tactics.arithmetic})
theorem bounded : DSL.Fixed.Stable (FrameProof.Words slots) {dsl}.methods := by
  verify_slot_bounds slots
theorem certified : Timed.Certified boot code creationPlan {dsl}.init slots Safe router events
    {dsl}.methods groups ready :=
  Batch.Local.certify (layout := fields) (reads := readIds) (writes := writeIds)
    deployed entries (by decide +kernel) queries updates (by verify_projection fields)
    (fun _ h => h.1) (by intro s; change {width} ≤ EVM.modulus; decide) (fun _ _ => rfl)
    preserved bounded
theorem total : Timed.Total boot code creationPlan {dsl}.init slots Safe router
    {dsl}.methods groups ready :=
  certified.total (by decide +kernel)
end FormalEVM.FixedRequest
"""
    return boot, proof.replace("decide +kernel", tactics.closed)


def obligations(source, ns, boot, code):
    dsl = "_root_." + ns
    expected = source + f"""
namespace FormalEVM.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
def Delivery : Prop :=
  ∃ p inv router gs ready,
    Timed.Certified {list(boot)} {list(code)} p {dsl}.init slots inv router events
      {dsl}.methods gs ready ∧
    Timed.Total {list(boot)} {list(code)} p {dsl}.init slots inv router
      {dsl}.methods gs ready ∧
    (∀ s, inv s → condition s) ∧
    (∀ a s, ready a s → condition a)
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem delivered : Delivery :=
  ⟨_, _, _, _, _, FixedRequest.certified, FixedRequest.total, fun _ h => h.2, fun _ _ h => h.2.2.2⟩
#print axioms delivered
end FormalEVM.Request
"""
    return expected, binding


def replay(files, trust):
    with TemporaryDirectory() as tmp:
        return auto_trust.check(files, Path(tmp), files["Expected.lean"], files["Request.lean"],
                                trust, ("FixedRequest",))


def run(action, path, directory, trust=None):
    if path.suffix != ".lean" or "." in path.stem:
        raise ValueError("fixed requires trusted Namespace.lean source")
    if trust is not None and trust not in auto_trust.POLICIES:
        raise ValueError("unsupported proof policy")
    if action not in ("explain", "verify", "build"):
        raise ValueError("unknown action")
    if action == "build" and directory.exists() and any(directory.iterdir()):
        raise FileExistsError("output folder must be empty")
    fixed._lake("build", *("FormalEVM." + m for m in MODULES))
    source = prelude(path)
    plan, getters, updates, methods, abi = propose(source, path.stem)
    if action == "explain":
        print(f"Fixed {path.stem}, {plan['width']} storage words")
        for row in getters.rows:
            print(f"  {row.name} 0x{methods[row.name][0]:08x} slot {row.slot} "
                  f"{row.kind}" + ("" if row.count is None else f"[{row.count}]"))
        for name, row in updates.rows.items():
            print(f"  {name} 0x{methods[name][0]:08x} {len(row['writes'])} writes, "
                  f"{len(row['logs'])} events")
        return
    out = fixed_update_image.compile_runtime(updates, getters=getters, methods=methods,
                                             order=list(methods))
    boot, proof = certificate(path.stem, plan, out, trust)
    code = out.code
    expected, binding = obligations(source, path.stem, boot, code)
    files = {"creation.hex": boot.hex()+"\n", "runtime.hex": code.hex()+"\n",
             "abi.json": json.dumps(abi, indent=2)+"\n", "Certificate.lean": proof,
             "Expected.lean": expected, "Request.lean": binding}
    if action == "verify":
        for name, data in files.items():
            if (directory / name).read_bytes() != data.encode():
                raise ValueError(f"{name} differs from local compilation")
    report = replay(files, trust)
    if report is not None:
        files["trust.json"] = json.dumps(report, sort_keys=True, indent=2)+"\n"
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
    print(f"{path.stem} {len(methods)} methods, creation {len(boot)}, runtime {len(code)} bytes, "
          f"trust {trust or 'kernel'}")
    return files


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["build", "verify"])
    parser.add_argument("source", type=Path, help="local trusted Lean source")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--trust", choices=auto_trust.POLICIES)
    args = parser.parse_args()
    run(args.action, args.source, args.directory, args.trust)
