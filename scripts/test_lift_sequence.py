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
    # A second image path exercises checked arithmetic, remote scratch, ABI
    # Error(string) and actual LOG2 bytes. This checks the instruction trace.
    # FormalEVM.ThreePool.Remove separately replays its semantic obligations.
    entry = labels["remove_liquidity.body"]
    route = lift_remote.trace(code, entry, effects=True, mixed=True, arithmetic=True)
    remove = lift_remote.module("FormalEVM.ThreePool", code, {"removeBody": (entry, True)},
                                mixed=True, arithmetic=True)
    if remove != (ROOT / "FormalEVM/ThreePool/RemoveHints.lean").read_text():
        raise AssertionError("stale checked arithmetic path in RemoveHints.lean")
    for part, count in {".invoke ": 1, ".move ": 4, ".reason": 3, ".log 2 ": 1, ".calc ": 10}.items():
        if route.count(part) != count:
            raise AssertionError(f"unexpected decoded occurrences of {part}")
    for tail in ("a0", "5f5fa1", "5f5f5fa5", "5ffd", "5f02", "5f1b"):
        broken = bytes.fromhex("60015f5d" + tail + "5f5f5d00")
        try:
            lift_remote.trace(broken, 0, effects=True, mixed=True)
        except ValueError:
            continue
        raise AssertionError(f"accepted stack underflow or invalid LOG in {tail}")

    return f"""import FormalEVM.IR.Auto.Remote.Sequence.Replay
import FormalEVM.ThreePool.Code

namespace FormalEVM.ThreePool
open IR.Auto.FrameProof.Remote.Sequence
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
def mixedOps : Trace := {route}
example : mixedOps.check code (EVM.jumpdests code) {entry+4} = true := by
  rw [destinations,fast_eq]
  decide +kernel
end FormalEVM.ThreePool

""" + """
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed World.Execution
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def req : Request := ⟨30, ⟨"f",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩, [12,42]⟩
def ret : DSL.Fixed.Flow (Result Unit) := .done {state := ()}
def sample (target : Nat) (args : List Nat) (compat : Bool) (req' : Request := req) :=
  Trace.eval (fun _ => 0) ⟨[],0⟩ {} 0 [] (fun _ _ _ => True)
    (.move (.shared 50 80) 7 42 .done)
    [target,0,28,68,0,32,target,42] {} (methodID req.method.canonical :: args)
    (.call req' (Token.resume compat ret))

example : sample 30 [12,42] true := by
  simp only [sample,Trace.eval,Token.resume,req,ret]
  exact ⟨trivial,by decide,rfl,rfl,by decide,rfl,fun _ _ _ _ _ => by simp [AbiCall.Ack.consumed, AbiCall.Ack.rest]⟩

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

def change : DSL.Fixed.Event := ⟨"Changed",[(.scalar .uint,false)]⟩
def notice (n : Nat) : DSL.Fixed.Log := ⟨change,[n]⟩

-- The first field is indexed and a fixed array stays in data. MSTORE at
-- offset 96 leaves gaps at 32 and 64. The second case reads 64 as zero.
def indexedVector : DSL.Fixed.Event := ⟨"Vector",[(.scalar .uint,true),(.vector .uint 3,false)]⟩

example (k x y : Nat) (hk : k < 2^256) (hx : x < 2^256) (hy : y < 2^256) :
    Trace.eval (fun _ => 0) ⟨[],0⟩ {} 0 [] (Agrees (fun _ => []) ⟨"f",[],[],false⟩ {})
      (.mstore (.word 2 (.log 2 .done)))
      [96,y,64,x,32,96,Eventful.tag indexedVector,k] {} []
      (.done ({state := (),logs := [⟨indexedVector, [k,0,x,y]⟩]} : Result Unit)) := by
  sequence_simp [indexedVector,hk,hx,hy]
  finish_sequence

example (x : Nat) :
    Trace.eval (fun _ => 0) ⟨[],0⟩ {} 0 [] (fun _ _ _ => True)
      (.mstore (.mload (.log 1 .done)))
      [96,x,64,32,Eventful.tag change] {} []
      (.done ({state := (), logs := [⟨change,[0]⟩]} : Result Unit)) := by
  sequence_simp [change]

-- Scratch words 1 and 2 from the request survive the child response.
-- Each log selects one of these words and leaves the other for the next LOG.
def records : Trace := .log 1 (.log 1 .done)
def windows := [32,32,Eventful.tag change,64,32,Eventful.tag change]
def emits (first second : Nat) :=
  Trace.eval (fun _ => 0) ⟨[],0⟩ {} 0 [] (fun _ _ _ => True)
    (.move (.shared 50 80) 7 42 records)
    ([30,0,28,68,0,32,30,42] ++ windows) {} (methodID req.method.canonical :: req.args)
    (.call req (Token.resume true (.done ({state := (),logs := [notice first,notice second]} : Result Unit))))

example : emits 12 42 := by
  rw [emits,sendStep]
  refine ⟨rfl,by decide,rfl,rfl,by decide,rfl,?_⟩
  intro clk v warm refund events
  sequence_simp [records,windows,notice,change,req,Token.resume]

example : ¬ emits 42 12 := by
  rw [emits,sendStep]
  intro h
  have ok := h.2.2.2.2.2.2 0 1 (fun _ => false) 0 []
  change ([Eventful.encodeLog 0 (notice 12), Eventful.encodeLog 0 (notice 42)] =
    [Eventful.encodeLog 0 (notice 42), Eventful.encodeLog 0 (notice 12)]) ∧ True at ok
  have data := congrArg (fun ls => ls.map Storage.Log.data) ok.1
  exact (by decide : [write 32 12,write 32 42] ≠ [write 32 42,write 32 12]) data

example : records.check [161,161,95,95,93,0] [] 0 := by decide +kernel
example : ¬ records.check [161,162,95,95,93,0] [] 0 := by decide +kernel
example : ¬ Trace.check [165,95,95,93,0] [] (.log 5 .done) 0 := by decide +kernel

-- Byte windows can start inside a word. An extending read must still
-- leave a word-indexed continuation, unless it has zero length.
example : Journal.fits [1,2] 5 33 := by simp [Journal.fits]
example : Journal.grow [1] 5 59 = [1,0] := by decide
example : ¬ Journal.fits [1] 5 60 := by simp [Journal.fits]
example : Journal.grow [1] (2^256-1) 0 = [1] := by decide

def domain (k : Nat) : Trace :=
  .op (.next (.push 1 k)) (.op (.next (.push 1 4)) (.op (.next .input)
    (.op (.next (.binary .lt)) (.op (.next .iszero) (.op (.next (.push 1 14))
      (.branch 14 .done .revert))))))

def plain (_ : Unit) : List Nat := []
def checkBool : Endpoint Unit :=
  action "checkBool" [.scalar .bool] (fun _ _ _ => .done {state := ()})
def checkIndex : Endpoint Unit :=
  action "checkIndex" [.scalar .int128] (fun _ _ n =>
    if DSL.Fixed.index n 3 = none then .fail else .done {state := ()})

example : Semantics (Eventful.Ready (fun _ => True) plain) plain checkBool (domain 2) := by
  one_boolean_sequence 4 [checkBool,plain,domain]

example : Semantics (Eventful.Ready (fun _ => True) plain) plain checkIndex (domain 3) := by
  one_index_sequence 4 3 [checkIndex,plain,domain]

example : (domain 2).check [96,2,96,4,53,16,21,96,14,87,95,95,93,0,91,95,95,253] [14] 0 = true := by
  decide +kernel

-- Accepting boolean word 2 would silently erase the ABI rejection.
example : ¬ Trace.eval (fun _ => 2) ⟨[],0⟩ {} 0 [] (fun (_ : Result Unit) _ _ => True)
    (domain 3) [] {} [] .fail := by
  intro h
  simp [domain, Trace.eval, safeOp, WP.Op.exec, EmitOp.eval, Checked.Plain.word, Proof.flag_zero] at h

-- A log emitted before another request cannot be hidden by the child's journal.
example : ¬ Trace.eval (fun _ => 0) ⟨[],0⟩ {} 0 [] (fun _ _ _ => True)
    (.log 0 (.move (.shared 50 80) 7 42 .done))
    [0,0,30,0,28,68,0,32,30,42] {} (methodID req.method.canonical :: req.args)
    (.call req (Token.resume true ret)) := by
  intro h
  rw [Trace.eval] at h
  split at h <;> try contradiction
  rw [sendStep] at h
  have bad := h.1
  contradiction

-- No successful continuation is justified after a checked overflow.
example : ¬ Trace.eval (fun _ => 0) ⟨[],0⟩ {} 0 [] (fun (_ : Result Unit) _ _ => True)
    (.calc .add 7 .done) [1,modulus-1] {} [] ret := by
  intro h
  simp only [Trace.eval, Arithmetic.eval] at h
  have bad := h.2.2.2.1 (by decide +kernel)
  contradiction

#print axioms Journal.step
#print axioms Journal.window
#print axioms Handles.events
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
    print("Checked guarded mixed paths, ABI lanes, call kind, optional acknowledgments, overflow and ordered logs.")


if __name__ == "__main__":
    main()
