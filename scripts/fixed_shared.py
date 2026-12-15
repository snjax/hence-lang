"""Compile Fixed contracts with a shared certified function and no handwritten proof."""
import json

import auto_trust
import fixed_views as views
from backend import constructor, fixed, fixed_kernel, fixed_kernel_image as image, three_math

# A local source import selects the library. No input from the package controls
# imports or executes code. Each library supplies both a replay and a width rule.
RAMP = "FormalEVM.DSL.Fixed.Ramp"
MODULES = (*image.IMPORTS, RAMP, "FormalEVM.ThreePool.Math.Ramp",
           "FormalEVM.ThreePool.Math.RampBounds", "FormalEVM.IR.Auto.InferKernel",
           "FormalEVM.EVM.Keccak")


def propose(source, ns):
    helpers = "\n".join("section\n" + "\n".join(
        line for line in text.splitlines() if not line.startswith("import ")) + "\nend\n"
        for text in (fixed.CONSTRUCTOR.read_text(), fixed.DRIVER.read_text(), fixed_kernel.driver()))
    request = source + helpers + f"""
namespace FormalEVM.FixedRequest
def shared := infer_kernel _root_.{ns}.methods using slots with_fn DSL.ThreePool.Math.ramp
#eval IR.Auto.Shared.exportGroup shared
#eval IR.Auto.Batch.Timed.printPlan _root_.{ns}.init slots
#eval abi.catalogue
#eval IO.println abi.json.compress
end FormalEVM.FixedRequest
"""
    result = fixed._lake("env", "lean", "--stdin", source=request)
    group, plan, catalogue, abi = map(json.loads, result.splitlines()[-4:])
    methods, _ = fixed.catalogue(catalogue)
    if len(methods) != len(group["uses"]) + 1:
        raise ValueError("shared function does not cover the API")
    return group, plan, abi


def history(ns, plan, boot, out, trust):
    """Close the generic deployment and arbitrary finite direct-history obligations."""
    tactics = auto_trust.Tactics(trust)
    ds = f"_root_.{ns}.methods"
    width = plan["width"]
    parts = dict(plan)
    del parts["width"]
    supplied = ".nil"
    for _ in out.arms:
        supplied = f"(.cons (fun _ _ h => ⟨h.1, h.2.2.1⟩) {supplied})"
    return f"""
namespace FormalEVM.FixedRequest
open EVM IR IR.Auto IR.Auto.FrameProof IR.Auto.Batch
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
open Image

{constructor.plan_decl(**parts)}
def boot : Bytes := {list(boot)}
def Safe (s : _root_.{ns}.State) := Words slots s ∧ condition s
def ready := Batch.Views.ready slots Safe
theorem deployed : Timed.Verified boot code creationPlan _root_.{ns}.init slots Safe := by
  verify_constructor_core with [Safe, condition, Words, slots, modulus] finish {tactics.arithmetic}
theorem bounded : DSL.Fixed.Stable (Words slots) {ds} := by
  verify_slot_bounds slots using [ThreePool.Words.amp ?_ ?_ ?_ ?_]
theorem preserved : DSL.Fixed.Stable Safe {ds} :=
  Batch.Local.stableAnd bounded (by verify_state_invariant condition finish {tactics.arithmetic})
theorem certified : Timed.Certified boot code creationPlan _root_.{ns}.init slots Safe table events
    {ds} groups ready :=
  ⟨deployed, Image.certified, {supplied},
    .ofStable Iff.rfl (by intro s; change {width} ≤ EVM.modulus; decide) preserved bounded,
    fun h eq ok => ⟨eq,ok,h⟩, fun _ _ => rfl⟩
theorem total : Timed.Total boot code creationPlan _root_.{ns}.init slots Safe table
    {ds} groups ready := certified.total (by decide +kernel)
end FormalEVM.FixedRequest
"""


def package(action, path, directory, trust, source, *, expected_calls, call_weights):
    ns = path.stem
    group, plan, abi = propose(source, ns)
    if action == "explain":
        print(f"Fixed {ns}, {plan['width']} storage words, shared ramp")
        print(f"  {group['name']} 0x{group['selector']:08x} view")
        for row, _ in group["uses"]:
            print(f"  {row['name']} 0x{row['selector']:08x} {len(row['writes'])} writes, "
                  f"{len(row['logs'])} events")
        return
    match = views._image(directory, "runtime") if action in ("verify", "renew") else None
    out = image.compile_runtime(group, three_math.emit_ramp, expected_calls=expected_calls,
                                call_weights=call_weights, match_code=match, creation_plan=plan)
    parts = dict(plan)
    del parts["width"]
    boot = constructor.creation(out.code, **parts)
    expected, binding = views.obligations(source, ns, boot, out.code)
    proof = "import Expected\n"
    proof += image.certificate(out, group, image.ramp, namespace="FormalEVM.FixedRequest.Image",
                               methods=f"_root_.{ns}.methods", storage="slots", events="events")
    proof += history(ns, plan, boot, out, trust)
    files = {"creation.hex": boot.hex()+"\n", "runtime.hex": out.code.hex()+"\n",
             "abi.json": json.dumps(abi, indent=2)+"\n", "Certificate.lean": proof,
             "Expected.lean": expected, "Request.lean": binding}
    if action == "verify":
        for name, data in files.items():
            if (directory / name).read_bytes() != data.encode():
                raise ValueError(f"{name} differs from local compilation")
    return files
