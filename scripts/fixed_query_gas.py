"""Reprice a shared Fixed query after replay, using the final linked subroutine."""
from backend import fixed_kernel_image as image


def modules(shared):
    return ("IR.Auto.Batch.QueryGas", "ThreePool.Math.Limits") if shared else ()


def source(ns, *, shared, files):
    if not shared:
        return ""
    # Both hints are regenerated from the DSL. Lean independently checks the
    # selected path at its ABI index, the library at its PC and the read plan.
    out, group = files.runtime, files.group
    kernel, _ = image.ramp(out.code, priced=True)
    index, = [i for i, arm in enumerate(out.arms) if arm[0] == group["selector"]]
    trace, reads, extra = image.query_replay(out.code, out.body_pc[index], group, kernel, "slots")
    rules = image.replay_rules("slots", kernel) + extra
    return f"""
{kernel.declaration()}
def queryPath : Query.Trace := {trace}
def queryIds : List Nat := [{index}]
def queries := Calls.queryEstimates
  (pre := Eventful.Ready (FrameProof.Words slots) slots) (slots := {reads})
  (indices := queryIds) (ts := [queryPath]) entry destinations wiring
  (by decide +kernel) (by unfold queryPath; replay_queries [{','.join(rules)}])
"""
