import FormalEVM.Market.Guards
import FormalEVM.Proof.MemOps

namespace FormalEVM.World.Execution.Gate
variable {p q : Process} {cost more : Nat}

def finalResult (j : State) (p : Process) (cost : Nat) (endState : State) (ex : Exit) : Option Outcome :=
  if p.env.gas < cost then some ⟨j,.exception,0,p.observations⟩
  else some ⟨if ex.success then endState else j,ex,p.env.gas-cost,p.observations⟩

theorem Linear.finish (path : Linear p cost q) {j s : State} {ex : Exit}
    (last : eval j q = finalResult j q more s ex) :
    eval j p = finalResult j p (cost+more) s ex := by
  unfold finalResult at *
  by_cases paid : cost ≤ p.env.gas
  · rw [path.paid paid j,last,path.gas,path.seen,Nat.sub_sub]
    simp only [
      show p.env.gas - cost < more ↔ p.env.gas < cost+more by omega]
  · rw [path.low (by omega) j,ite_eq_left (by omega)]

theorem Linear.returned (path : Linear p cost q) {data : Bytes}
    (halted : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 false data) (j : State) :
    eval j p = finalResult j p cost q.journal (.returned data) := by
  unfold finalResult
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    simpa only [path.gas,path.seen,Nat.sub_zero,close,Exit.success,Bool.false_eq_true,↓reduceIte]
      using halt (halt_pure halted (Nat.zero_le _)) j

end FormalEVM.World.Execution.Gate

namespace FormalEVM.Market
open World World.Execution
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

theorem replyValid : 571 ∈ EVM.jumpdests code := by rw [destinations]; decide

/-- The shared uint256 reply accepts any previous scratch memory covering
    the output word. Nothing below the output on the stack is consumed. -/
theorem reply {p : Process} {v : Nat} {xs : List Nat} {m : Bytes} (img : image p = code)
    (cpu : p.cpu = ⟨571,v::xs,m⟩) (fits : 0+32 ≤ m.length) (room : xs.length ≤ 1022) (j : State) :
    eval j p = Gate.finalResult j p 11 p.journal (.returned (EVM.write 32 v)) := by
  let buf := EVM.put m 0 (EVM.write 32 v)
  have path : EVM.Path (image p) (Pure.input p.env) p.cpu 11 ⟨577,0::32::xs,buf⟩ := by
    rw [img,cpu]
    refine EVM.Path.first (g:=1) (b:=⟨572,v::xs,m⟩) rfl (by simp; omega) ?_
    refine EVM.Path.first (g:=2) (b:=⟨573,0::v::xs,m⟩) rfl (by simp; omega) ?_
    refine EVM.Path.first (b:=⟨574,xs,buf⟩) (EVM.storePaid rfl fits rfl) (by simp; omega) ?_
    refine EVM.Path.first (g:=3) (b:=⟨576,32::xs,buf⟩) rfl (by simp; omega) ?_
    exact EVM.Path.first (g:=2) rfl (by simp; omega) (.refl _)
  refine (Gate.Linear.pure path).returned ?_ j
  change EVM.step (image p) _ ⟨577,0::32::xs,buf⟩ = _
  rw [img]
  change EVM.Action.halt (EVM.expand buf 0 32) false (EVM.slice buf 0 32) = _
  have shape : buf = EVM.write 32 v ++ m.drop 32 := by
    have ne : EVM.write 32 v ≠ [] := by
      intro h
      have len := EVM.write_length 32 v
      rw [h] at len
      contradiction
    simp [buf,EVM.put,EVM.slice,ne]
  have len : 0+32 ≤ buf.length := by simp [shape]
  rw [EVM.paidMemory len,EVM.sliceTaken len,List.drop_zero,shape]
  have take := List.take_left (l₁ := EVM.write 32 v) (l₂ := m.drop 32)
  rw [EVM.write_length] at take
  rw [take]

end FormalEVM.Market
