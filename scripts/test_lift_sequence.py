"""Check rejection at both hint recovery and semantic certification boundaries."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import lift_remote, three_pool


def controls():
    code, labels, _ = three_pool.runtime()
    starts = {"withdrawBody": (labels["withdraw_admin_fees.body"], True)}
    hint = lift_remote.module("FormalEVM.ThreePool", code, starts, mixed=True)
    path = ROOT / "FormalEVM/ThreePool/SequenceHints.lean"
    if hint != path.read_text():
        raise AssertionError(f"stale generated path in {path}")
    if ".move " not in hint or ".invoke " not in hint:
        raise AssertionError("expected both CALL and STATICCALL")
    start = starts["withdrawBody"][0]
    move = code.index(bytes.fromhex("5af1"), labels["pay"])
    read = code.index(bytes.fromhex("5afa"), labels["funds"])
    for pos in [start, move+1, read+1, read+8, labels["coinReply"]+6, labels["truth"]+11]:
        bad = bytearray(code)
        bad[pos] ^= 1
        try:
            lift_remote.trace(bad, start, effects=True, mixed=True)
        except ValueError:
            continue
        raise AssertionError(f"decoded mutated helper at {pos}")
    for options in (dict(effects=True), dict(mixed=True), dict(mixed=True, effects=True, fuel=16)):
        try:
            lift_remote.trace(code, start, **options)
        except ValueError:
            continue
        raise AssertionError(f"invalid policy accepted {options}")
    return """import FormalEVM.IR.Auto.Remote.Sequence.Replay
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed World.Execution

def req : Request := ⟨30, ⟨"f",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩, [12,42]⟩
def ret : DSL.Fixed.Flow (Result Unit) := .done {state := ()}
def sample (target : Nat) (args : List Nat) (compat : Bool) (req' : Request := req) :=
  Trace.eval (fun _ => 0) ⟨[],0⟩ {} 0 [] (fun _ _ _ => True)
    (.move (.shared 50 80) 7 42 .done)
    [target,0,28,68,0,32,target,42] {} (methodID req.method.canonical :: args)
    (.call req' (Token.resume compat ret))

example : sample 30 [12,42] true := by
  simp only [sample,Trace.eval,Token.resume,req,ret]
  exact ⟨trivial,by decide,rfl,rfl,by decide,rfl,fun _ _ _ _ _ => by simp [AbiCall.Ack.compat]⟩

example : ¬ sample 30 [12,42] false := by
  intro h
  simp only [sample,Trace.eval] at h
  have wrong := congrFun h.2.2.2.2.2.1 (.returned [])
  change DSL.Fixed.Flow.fail = ret at wrong
  contradiction

example : ¬ sample 31 [12,42] true := by
  intro h
  simp only [sample,Trace.eval] at h
  exact (by decide : (31 : Nat) ≠ 30) (congrArg (·.headD 0) h.2.2.1)

example : ¬ sample 30 [42,12] true := by
  intro h
  simp only [sample,Trace.eval] at h
  exact (by decide : (42 : Nat) ≠ 12) (congrArg (fun a => a.tail.headD 0) h.2.2.2.1)

example : ¬ sample 30 [12,42] true {req with method := {req.method with view := true}} := by
  intro h
  simp only [sample,Trace.eval] at h
  have bad := h.2.1
  contradiction

#print axioms Trace.sound
#print axioms certify
#print axioms Handles.rollback
#print axioms Handles.missing
#print axioms Handles.result
end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
"""


def main():
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        f = Path(tmp) / "SequenceControls.lean"
        f.write_text(controls())
        subprocess.run(["lean", "--trust=0", f], check=True, cwd=ROOT,
                       env=dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean")))
    print("Checked guarded mixed paths, ABI lanes, call kind and optional acknowledgments.")


if __name__ == "__main__":
    main()
