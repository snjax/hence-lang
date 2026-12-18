"""Compile Fixed contracts with computed views and local methods."""
import json

import auto_trust
import fixed_views as views
from backend import constructor, fixed, fixed_arithmetic, fixed_kernel, fixed_kernel_image as image
from backend import fixed_update_image, fixed_updates, three_math

# A local source import selects the library. No input from the package controls
# imports or executes code. Each library supplies both a replay and a width rule.
RAMP = "FormalEVM.DSL.Fixed.Ramp"
MODULES = (*image.IMPORTS, "FormalEVM.IR.Auto.GroupReady", RAMP, "FormalEVM.ThreePool.Math.Ramp",
           "FormalEVM.ThreePool.Math.RampBounds", "FormalEVM.IR.Auto.InferKernel",
           "FormalEVM.EVM.Keccak")


ARITHMETIC = "FormalEVM.DSL.Fixed.Arithmetic"
ARITHMETIC_MODULES = (*image.IMPORTS, "FormalEVM.IR.Auto.GroupReady", ARITHMETIC,
                      "FormalEVM.IR.Auto.InferArithmetic", "FormalEVM.IR.Auto.ViewReplay",
                      "FormalEVM.EVM.Keccak")


def propose(source, ns, *, arithmetic=False):
    if arithmetic:
        driver = fixed_updates.DRIVER.read_text()
        probe = f"""
def shared := infer_arithmetic _root_.{ns}.methods using slots
def used := shared.rows"""
        report = "IO.println (Lean.toJson shared.plans).compress"
    else:
        driver = fixed_kernel.driver()
        probe = f"""
def shared := infer_kernel_rows _root_.{ns}.methods using slots with_fn DSL.ThreePool.Math.ramp
def used := shared.queries ++ shared.actions.map Prod.fst"""
        report = "IR.Auto.Shared.exportGroup shared.plan"
    helpers = "\n".join("section\n" + "\n".join(
        line for line in text.splitlines() if not line.startswith("import ")) + "\nend\n"
        for text in (fixed.CONSTRUCTOR.read_text(), fixed.DRIVER.read_text(),
                     fixed.GETTERS.read_text(), driver))
    request = source + helpers + f"""
namespace FormalEVM.FixedRequest
{probe}
def locals := _root_.{ns}.methods.zipIdx.filterMap fun (d, i) =>
  if used.contains i then none else some d
def fields := infer_reads (locals.filter fun d => d.header.view) using slots
def plans := infer_updates (locals.filter fun d => !d.header.view) using slots
#eval {report}
#eval IR.Auto.Batch.Timed.printPlan _root_.{ns}.init slots
#eval IR.Auto.Surface.getters fields
#eval IR.Auto.Update.exportPlans plans
#eval abi.catalogue
#eval IO.println abi.json.compress
#eval IO.println (Lean.toJson (abi.methods.map DSL.Fixed.Header.name)).compress
end FormalEVM.FixedRequest
"""
    result = fixed._lake("env", "lean", "--stdin", source=request)
    group, plan, reads, actions, catalogue, abi, order = map(json.loads, result.splitlines()[-7:])
    methods, _ = fixed.catalogue(catalogue)
    coverage = fixed.EntryCoverage(methods)
    getters = fixed.Getters.parse(reads)
    if arithmetic:
        for row in group:
            coverage.take(row["name"])
        group = fixed_arithmetic.Views(getters, tuple(
            fixed_arithmetic.Calculation.plan(row, methods) for row in group))
    else:
        coverage.take(group["name"])
        for row, _ in group["uses"]:
            coverage.take(row["name"])
    for row in reads:
        coverage.take(row[0])
    for row in actions:
        coverage.take(row["name"])
    coverage.finish()
    updates = fixed_updates.Updates(actions) if actions else None
    return group, plan, abi, order, getters if reads else None, updates, methods


def history(ns, plan, boot, trust, *, code, has_reads, arithmetic=False):
    """Close the generic deployment and arbitrary finite direct-history obligations."""
    tactics = auto_trust.Tactics(trust)
    ds = f"_root_.{ns}.methods"
    rule = "" if arithmetic else "ThreePool.Words.amp ?_ ?_ ?_ ?_"
    width = plan["width"]
    parts = dict(plan)
    del parts["width"]
    invariant = "Surface.Narrow fields" if has_reads else "Words slots"
    unfold = "Surface.Narrow, fields, Surface.scalar, Surface.array" if has_reads else "Words, slots, modulus"
    stable = "(by verify_field_bounds fields with [])" if has_reads else "bounded"
    projection = """theorem projection : Surface.Projection fields slots := by verify_projection fields
""" if has_reads else ""
    read = """
      | exact (projection.represents_iff h.1 h.2.1 (addressable _)).mpr h.2.2.1""" if has_reads else ""
    return f"""
namespace FormalEVM.FixedRequest
open EVM IR IR.Auto IR.Auto.FrameProof IR.Auto.Batch
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
open Image

{views.runtime_checks(ds.removesuffix(".methods"), code, "Image.entry", tactics.closed, "DSL.Fixed.Endpoint.header")}
{constructor.plan_decl(**parts)}
def boot : Bytes := {list(boot)}
def Safe (s : _root_.{ns}.State) := {invariant} s ∧ condition s
def ready := Batch.Views.ready slots Safe
theorem deployed : Timed.Verified boot code creationPlan _root_.{ns}.init slots Safe := by
  verify_constructor_core with [Safe, condition, {unfold}] finish {tactics.arithmetic}
theorem bounded : DSL.Fixed.Stable (Words slots) {ds} := by
  verify_slot_bounds slots using [{rule}]
theorem preserved : DSL.Fixed.Stable Safe {ds} :=
  Batch.Local.stableAnd (P := {invariant}) (Q := condition) {stable}
    (by verify_state_invariant condition finish {tactics.arithmetic})
theorem addressable (s : _root_.{ns}.State) : (slots s).length ≤ EVM.modulus := by
  change {width} ≤ EVM.modulus
  decide
{projection}theorem supplied : Coverage.Supplied ready slots groups := by
  supply_groups groups with h =>
    first
      | exact ⟨h.1, h.1.words h.2.1 (addressable _)⟩{read}
theorem certified : Timed.Certified boot code creationPlan _root_.{ns}.init slots Safe table events
    {ds} groups ready :=
  ⟨deployed, Image.certified, supplied,
    .ofStable Iff.rfl addressable preserved bounded,
    fun h eq ok => ⟨eq,ok,h⟩, fun _ _ => rfl⟩
theorem total : Timed.Total boot code creationPlan _root_.{ns}.init slots Safe table
    {ds} groups ready := certified.total (by decide +kernel)
end FormalEVM.FixedRequest
"""


class SharedFiles(dict):
    """Keep locally regenerated layout hints in memory, outside the package files."""

    def __init__(self, files, runtime, group):
        super().__init__(files)
        self.runtime = runtime
        self.group = group


def package(action, path, directory, trust, source, *, expected_calls, call_weights, arithmetic=False,
            allow_constructor_suffix=False, inline_images=False):
    ns = path.stem
    group, plan, abi, order, getters, updates, methods = propose(source, ns, arithmetic=arithmetic)
    if action == "explain":
        print(f"Fixed {ns}, {plan['width']} storage words, " + ("checked views" if arithmetic else "shared ramp"))
        if arithmetic:
            for row in group.calculations:
                print(f"  {row.name} 0x{row.selector:08x} view, checked arithmetic")
        else:
            print(f"  {group['name']} 0x{group['selector']:08x} view")
        if getters:
            for r in getters.rows:
                print(f"  {r.name} 0x{methods[r.name][0]:08x} slot {r.slot} {r.kind}")
        actions = [] if arithmetic else [row for row, _ in group["uses"]]
        if updates:
            actions.extend(updates.rows.values())
        for row in actions:
            print(f"  {row['name']} 0x{row['selector']:08x} {len(row['writes'])} writes, "
                  f"{len(row['logs'])} events")
        return
    plan = dict(plan, allow_suffix=allow_constructor_suffix)
    match = views._image(directory, "runtime") if action in ("verify", "renew") else None
    options = dict(expected_calls=expected_calls, call_weights=call_weights, match_code=match,
                   creation_plan=plan, order=order, methods=methods)
    if arithmetic:
        writes = updates or fixed_updates.Updates(())
        while True:
            try:
                out = fixed_update_image.compile_runtime(writes, getters=group, **options)
                break
            except ValueError:
                if match is None or (previous := group.archive()) is None:
                    raise
                group = previous
    else:
        out = image.compile_runtime(group, three_math.emit_ramp, getters=getters, updates=updates, **options)
    parts = dict(plan)
    del parts["width"]
    boot = constructor.creation(out.code, **parts)
    expected, binding = views.obligations(source, ns, boot, out.code, inline_images=inline_images,
                                          archive=directory if match is not None else None,
                                          allow_constructor_suffix=allow_constructor_suffix)
    proof = "import Expected\n"
    proof += image.certificate(out, group, None if arithmetic else image.ramp, namespace="FormalEVM.FixedRequest.Image",
                               methods=f"_root_.{ns}.methods", storage="slots", events="events")
    proof += history(ns, plan, boot, trust, code=out.code, has_reads=getters is not None, arithmetic=arithmetic)
    files = {"creation.hex": boot.hex()+"\n", "runtime.hex": out.code.hex()+"\n",
             "abi.json": json.dumps(abi, indent=2)+"\n", "Certificate.lean": proof,
             "Expected.lean": expected, "Request.lean": binding}
    if action == "verify":
        for name, data in files.items():
            if (directory / name).read_bytes() != data.encode():
                raise ValueError(f"{name} differs from local compilation")
    return SharedFiles(files, out, group)
