"""Reprice computed Fixed queries after checking the final linked paths."""
from backend import fixed_arithmetic, fixed_kernel_image as image


def modules(shared, arithmetic=False):
    if arithmetic:
        return ("IR.Auto.Batch.QueryGas",)
    return ("IR.Auto.Batch.QueryGas", "ThreePool.Math.Limits") if shared else ()


def arithmetic_rows(files):
    group = getattr(files, "group", None)
    if isinstance(group, fixed_arithmetic.Views):
        plans = {r.selector: r for r in group.calculations}
        return [(i, plans[tag]) for i, (tag, *_) in enumerate(files.runtime.arms) if tag in plans]
    return []


def source(ns, *, shared, files):
    if not shared:
        return ""
    # Both hints are regenerated from the DSL. Lean independently checks the
    # selected path at its ABI index, the library at its PC and the read plan.
    out, group = files.runtime, files.group
    if rows := arithmetic_rows(files):
        return "".join(f"""
def queryIds{i} : List Nat := [{i}]
def queries{i} := Calls.queryEstimates
  (pre := Eventful.Ready (FrameProof.Words slots) slots) (slots := fun _ _ => {list(row.reads)})
  (indices := queryIds{i}) (ts := [path{i}]) entry destinations wiring
  (by decide +kernel) queryProof{i}
""" for i, row in rows)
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
