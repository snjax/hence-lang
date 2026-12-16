"""Price local state transitions in the privately regenerated Fixed certificate."""
from backend import fixed_kernel_image as image


def modules(shared):
    return ("IR.Auto.Batch.FlowEstimates",)


def paired(files):
    return bool(files and "def pairWriteIds :" in files["Certificate.lean"])


def pair_source(ns):
    # A delegated spend requires the allowance cell selected by the actual
    # caller and calldata. Reuse the very same pre/post and traces as replay.
    return f"""
def pairReads := Calls.pairEstimates
  (ds := _root_.{ns}.methods) (indices := pairReadIds) (ts := pairPaths)
  pairBase entries destinations wired (by decide +kernel) (by replay_pair_reads)

def pairActions := Calls.widthInputEstimates (Calls.widthInputSchedule
  (ds := _root_.{ns}.methods) (indices := pairWriteIds) (ts := pairChanges)
  (requirement := Batch.PairWrites.premise slots pairBase)
  (post := Batch.PairWrites.after events slots pairBase)
  entries destinations wired (by verify_guard_paths) pairSemantics)
"""


def source(ns, *, shared, files):
    # The ordinary certificate supplies both lists even when empty. Shared
    # images omit them if there are no local updates alongside the kernel.
    ids, traces = "writeIds", "changes"
    if shared:
        entry, wire = "entry", "wiring"
        if not image.partitions(files.runtime, files.group)[2]:
            ids, traces = "[]", "[]"
        invariant = "(FrameProof.Words slots)"
        rules = ""
    else:
        entry, wire = "entries", "wired"
        invariant = "(fun a => FrameProof.Words slots a ∧ Safe a)"
        rules = " using [Safe, fields, condition]"
    witness = f"(by replay_updates slots with events{rules})"
    if not shared and "theorem localSemantics :" in files["Certificate.lean"]:
        witness = "FixedRequest.localSemantics"
    typed = not shared and "IR.Auto.Update.certifySelectedHeaders " in files["Certificate.lean"]
    schedule = "widthHeader" if typed else "width"
    relation = "WithReply" if typed else "Agrees"
    return f"""
def actions := Calls.{schedule}Estimates (Calls.{schedule}Schedule
  (ds := _root_.{ns}.methods) (indices := {ids}) (ts := {traces})
  (pre := Eventful.Ready {invariant} slots) (post := Eventful.{relation} events slots)
  {entry} destinations {wire} (by verify_guard_paths) {witness})
def actionIds : List Nat := if actions.isSome then {ids} else []
"""
