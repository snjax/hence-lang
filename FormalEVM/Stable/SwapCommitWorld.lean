import FormalEVM.Stable.SwapCommit
import FormalEVM.Proof.Fees
import FormalEVM.Stable.Paid
import FormalEVM.Stable.SwapCommitPaths
import FormalEVM.Stable.SeedCommitRelease

namespace FormalEVM.Stable.SwapCommit
open EVM World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

theorem start_credit (p : Process) (asset : World.Address)
    (x y z dl input output px py unitOut paid u charge : Nat) (tail : List Nat) :
    (Batch.credit p asset paid (scratch ([x,y,z,dl,input,output,px,py,unitOut,paid,u,charge] ++ tail))).done =
    start p.env.sender.val (Batch.n p) paid charge input output px py unitOut u tail := by
  have cut (xs : List Nat) :
      (scratch ([x,y,z,dl] ++ xs)).drop 128 = scratch xs := by
    have join : scratch ([x,y,z,dl] ++ xs) = scratch [x,y,z,dl] ++ scratch xs :=
      List.flatMap_append
    rw [join,←show (scratch [x,y,z,dl]).length = 128 by simp,List.drop_left]
  have preserved : (scratch ([x,y,z,dl,input,output,px,py,unitOut,paid,u,charge] ++ tail)).drop 128 =
      scratch ([input,output,px,py,unitOut,paid,u,charge] ++ tail) := cut _
  simp only [Batch.credit,Batch.send,Transfer.done,V1.Packet.tail,V1.Packet.w2,V1.Packet.w3,
    Bool.false_eq_true,↓reduceIte,start,preserved]
  simp only [scratch,List.flatMap_cons,
    List.append_assoc,List.cons_append,List.nil_append]

theorem topic : read 32 (code.drop 1277) = swapTopic := by decide +kernel
attribute [local irreducible] swapTopic

variable {dx paid charge input output px py unitOut u : Nat} {tail : List Nat}

def payload (sender dx paid charge px py unitOut u : Nat) (tail : List Nat) :=
  scratch ([1,sender,paid,dx,paid,charge,px,py,unitOut,paid,u,charge] ++ tail)

theorem logged (i : Input) (e : Storage.Env) (s : Storage.State)
    (w : e.static = false) (sender dx paid charge input output px py unitOut u : Nat) (tail : List Nat) :
    Storage.Plain code i e ⟨1275,[input,output],payload sender dx paid charge px py unitOut u tail⟩ s
      (11+2643+4) ⟨1316,[0,0],payload sender dx paid charge px py unitOut u tail⟩
      {s with logs := s.logs ++ [swapLog e.self e.caller input output dx paid charge]} := by
  let m := payload sender dx paid charge px py unitOut u tail
  have addr := topics i e s input output m
  rw [topic] at addr
  refine Storage.join (Storage.join addr (Storage.one (g := 2643) (b := ⟨1314,[],m⟩)
    (t := {s with logs := s.logs ++ [swapLog e.self e.caller input output dx paid charge]})
    ?_ (by simp))) (unlock i e _ m)
  change Storage.extra 0xa4 e ⟨1313,[96,96,swapTopic,e.caller,input,output],m⟩ s = _
  have fits : 96 + 96 ≤ m.length := by simp [m,payload]; omega
  have nop : Storage.extend m 96 96 = m := ite_eq_left (Or.inr fits)
  simp only [Storage.extra,w,paidMemory fits,nop,sliceTaken fits]
  rfl

theorem commit (i : Input) (e : Storage.Env) (s : Storage.State)
    (w : e.static = false) (bounds : Bounds input output px py unitOut paid u charge) (dx : Nat)
    (tail : List Nat) :
    Storage.Measured code i e (start e.caller dx paid charge input output px py unitOut u tail) s
      (meter e s input output (firstWord px u) (secondWord py unitOut paid charge))
      ⟨1316,[0,0],payload e.caller dx paid charge px py unitOut u tail⟩
      (post e s input output (firstWord px u) (secondWord py unitOut paid charge) dx paid charge) := by
  let a := s.store e input (firstWord px u)
  let b := a.store e output (secondWord py unitOut paid charge)
  have src := reserveIn i e s e.caller paid dx input output px py unitOut u charge tail
    bounds.oldX bounds.newX bounds.src
  have dst := reserveOut i e a e.caller paid dx input output px py unitOut u charge tail
    bounds.payout bounds.fee bounds.unit bounds.oldY bounds.fee bounds.dst
  have data := eventData i e b e.caller paid dx input output px py unitOut u charge tail
    bounds.dst bounds.src bounds.payout bounds.fee
  have log := logged i e b w e.caller dx paid charge input output px py unitOut u tail
  have one := src.trans (Storage.writeStep rfl w (by simp))
  have two := (one.trans dst).trans (Storage.writeStep rfl w (by simp))
  have closed := Storage.join data log
  exact two.trans closed

theorem returned (i : Input) (sender dx paid charge px py unitOut u : Nat) (tail : List Nat) :
    EVM.step code i ⟨1321,[128,32],payload sender dx paid charge px py unitOut u tail⟩ =
      .halt 0 false (write 32 paid) := by
  let m := payload sender dx paid charge px py unitOut u tail
  have fits : 128 + 32 ≤ m.length := by simp [m,payload]; omega
  change Action.halt (expand m 128 32) false (slice m 128 32) = _
  rw [paidMemory fits, sliceTaken fits]
  rfl

/-- Includes both SSTORE stipend guards, LOG4, release and the return
    payload. This conservative bound is valid even for two cold slots. -/
theorem meterBound (e : Storage.Env) (s : Storage.State) (input output first second : Nat) :
    ((meter e s input output first second).seq (.fixed 106)).Within 47090 := by
  open Storage.Meter in
  exact (((((fixedWithin 34).seq (putWithin s e input first)).seq (fixedWithin 56)).seq
    (putWithin (s.store e input first) e output second)).seq
    (fixedWithin (36 + 11 + 2643 + 4))).seq (fixedWithin 106)

theorem exec {p : Process}
    (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = start p.env.sender.val dx paid charge input output px py unitOut u tail)
    (bounds : Bounds input output px py unitOut paid u charge)
    (entry : State) :
    eval entry p = some (receipt p input output (firstWord px u) (secondWord py unitOut paid charge)
      dx paid charge entry) := by
  have path := commit (World.Pure.input p.env) (context p.journal p.env) (project p.journal p.env.owner)
    w bounds dx tail
  change p.cpu = start (context p.journal p.env).caller dx paid charge input output px py unitOut u tail at cpu
  rw [←cpu] at path
  exact release (extra := 6) installed w path rfl (by simp)
    (fun i e st => sendResult i e st _) (fun i => returned i _ _ _ _ _ _ _ _ _) entry

end FormalEVM.Stable.SwapCommit
