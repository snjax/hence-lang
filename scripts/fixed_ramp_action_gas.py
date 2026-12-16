"""Check a complete local Flow per action calling the shared ramp routine."""
from backend import fixed_kernel_image as image


def rows(files):
    if files is None:
        return []
    runtime = files.runtime
    uses, _, _ = image.partitions(runtime, files.group)
    return [(i, uses[arm[0]]) for i, arm in enumerate(runtime.arms) if arm[0] in uses]


def source(ns, *, shared, files):
    selected = rows(files) if shared else []
    if not selected:
        return ""
    # fixed_query_gas declares the priced kernel once. The actions can use
    # different replay tactics and conditions even inside a single image.
    out = files.runtime
    kernel, _ = image.ramp(out.code, priced=True)
    base = image.replay_rules("slots", kernel)
    text = []
    for i, use in selected:
        trace, replay = image.action_replay(out.code, out.body_pc[i], use, kernel, base)
        text.append(f"""
def rampPath{i} : FrameProof.Flow := {trace}
def rampActions{i} := Calls.flowEstimates (Calls.flowSchedule
  (ds := _root_.{ns}.methods) (indices := [{i}]) (ts := [rampPath{i}])
  (pre := Eventful.Ready (FrameProof.Words slots) slots) (post := Eventful.Agrees events slots)
  entry destinations wiring (by decide +kernel)
  (by unfold rampPath{i}; {replay}))
def rampIds{i} : List Nat := if rampActions{i}.isSome then [{i}] else []
""")
    return "".join(text)
