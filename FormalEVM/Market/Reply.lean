import FormalEVM.World.GateFinish
import FormalEVM.Market.Guards
import FormalEVM.Proof.MemOps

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
