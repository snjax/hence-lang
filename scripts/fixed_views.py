"""Compile a trusted local Fixed view contract. Treat exported files solely as data."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import auto_trust

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend import bucket, constructor, fixed, generate, lift

MODULES = ("IR.Auto.Batch.Views", "IR.Auto.Batch.Layout", "DSL.Fixed.Json",
           "DSL.Fixed.Syntax", "IR.Auto.Batch.Infer")


def prelude(path):
    ns = path.stem
    fixed.validate_names(ns)
    imports = "".join(f"import FormalEVM.{m}\n" for m in MODULES)
    return imports + path.read_text() + f"""

namespace FormalEVM.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def slots := flat_slots _root_.{ns}.State
def abi : Interface := ⟨_root_.{ns}.init.inputs, _root_.{ns}.methods.map Endpoint.header, []⟩
end FormalEVM.FixedRequest
"""


def propose(source, ns):
    helpers = "\n".join("section\n" + "\n".join(
        line for line in path.read_text().splitlines() if not line.startswith("import "))
        + "\nend\n" for path in (fixed.CONSTRUCTOR, fixed.DRIVER, fixed.GETTERS))
    request = source + helpers + f"""
namespace FormalEVM.FixedRequest
def fields := infer_reads _root_.{ns}.methods using slots
#eval IR.Auto.Batch.Timed.printPlan _root_.{ns}.init slots
#eval IR.Auto.Surface.getters fields
#eval abi.catalogue
#eval IO.println abi.json.compress
end FormalEVM.FixedRequest
"""
    out = fixed._lake("env", "lean", "--stdin", source=request)
    plan, reads, rows, abi = map(json.loads, out.splitlines()[-4:])
    methods, _ = fixed.catalogue(rows)
    getters = fixed.Getters.parse(reads)
    if not getters.rows or set(getters.names) != set(methods) or not all(
            view for _, _, view in methods.values()):
        raise ValueError("expected a nonempty API of storage views")
    return plan, getters, methods, abi


def emit(getters, methods):
    tags = [methods[n][0] for n in getters.names]
    mode = bucket.choose(tags, False)
    stub = bucket.prefix(dict.fromkeys(tags, 0), None, mode, gate=True)
    image = generate.Image()
    image.emit("0 " * 56 + "reject: " + "0 " * (len(stub) - 56))
    image.emit("reply: DEST 0 STORE 32 0 RETURN")

    def arm(name):
        count = methods[name][1]
        size = f"{4+count*32} SIZE LT OR" if count else ""
        image.emit(f"entry.{name}: DEST POP VALUE {size} @reject JUMPI entry.{name}.body:")

    getters.emit(arm, image.emit, arg="4 LOAD", reject="@reject JUMPI", reply="@reply JUMP")
    linked = image.link()
    targets = {methods[n][0]: image.labels["entry." + n] for n in getters.names}
    front = bucket.prefix(targets, None, mode, gate=True)
    if len(front) != len(stub):
        raise ValueError("routing prefix changed width while linking")
    code = bytes(front + linked[len(stub):])
    traces = ",\n".join(lift.trace(code, image.labels["entry."+n+".body"]) for n in getters.names)
    sizes = [4 + methods[n][1]*32 for n in getters.names]
    return code, mode, targets, traces, sizes


def certificate(ns, plan, out, trust):
    code, mode, targets, traces, sizes = out
    plan = plan.copy()
    width = plan.pop("width")
    boot = constructor.creation(code, **plan)
    nodes = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc in targets.items())
    route = ".divisor " + str(mode) if isinstance(mode, int) else "." + mode
    dsl = "_root_." + ns
    proof = f"""import Expected
namespace FormalEVM.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def fields := infer_reads {dsl}.methods using slots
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

def Safe (s : {dsl}.State) := Surface.Narrow fields s
theorem deployed : Timed.Verified boot code creationPlan {dsl}.init slots Safe := by
  verify_constructor with [Surface.Narrow, fields, Surface.scalar, Surface.array]
def groups := Batch.Views.groups {dsl}.methods fields
def ready := Batch.Views.ready slots Safe
theorem certified : Timed.Certified boot code creationPlan {dsl}.init slots Safe router []
    {dsl}.methods groups ready :=
  Batch.Views.certify (layout := fields) (tags := tags) (ts := paths) deployed entries destinations
    (by verify_read_paths) (by replay_reads) wired rfl (by verify_projection fields)
    (fun _ h => h) (by intro s; change {width} ≤ EVM.modulus; decide) (fun _ _ => rfl)
theorem total : Timed.Total boot code creationPlan {dsl}.init slots Safe router
    {dsl}.methods groups ready :=
  certified.total (by decide +kernel)
end FormalEVM.FixedRequest
"""
    return boot, proof.replace("decide +kernel", auto_trust.Tactics(trust).closed)


def obligations(source, ns, boot, code):
    dsl = "_root_." + ns
    expected = source + f"""
namespace FormalEVM.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch FixedRequest
set_option maxRecDepth 64000
def Delivery : Prop :=
  ∃ p inv router gs ready,
    Timed.Certified {list(boot)} {list(code)} p {dsl}.init slots inv router []
      {dsl}.methods gs ready ∧
    Timed.Total {list(boot)} {list(code)} p {dsl}.init slots inv router
      {dsl}.methods gs ready
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem delivered : Delivery :=
  ⟨_, _, _, _, _, FixedRequest.certified, FixedRequest.total⟩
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
    if trust not in (None, "native"):
        raise ValueError("fixed supports kernel checks or --trust native")
    if action not in ("explain", "verify", "build"):
        raise ValueError("unknown action")
    if action == "build" and directory.exists() and any(directory.iterdir()):
        raise FileExistsError("output folder must be empty")
    fixed._lake("build", *("FormalEVM." + m for m in MODULES))
    source = prelude(path)
    plan, getters, methods, abi = propose(source, path.stem)
    if action == "explain":
        print(f"Fixed {path.stem}, {plan['width']} storage words")
        for row in getters.rows:
            print(f"  {row.name} 0x{methods[row.name][0]:08x} slot {row.slot} "
                  f"{row.kind}" + ("" if row.count is None else f"[{row.count}]"))
        return
    out = emit(getters, methods)
    boot, proof = certificate(path.stem, plan, out, trust)
    code = out[0]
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["build", "verify"])
    parser.add_argument("source", type=Path, help="local trusted Lean source")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--trust", choices=["native"])
    args = parser.parse_args()
    run(args.action, args.source, args.directory, args.trust)
