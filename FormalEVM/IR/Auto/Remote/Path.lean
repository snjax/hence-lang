import FormalEVM.IR.Auto.Arithmetic
import FormalEVM.IR.Auto.Kernel
import FormalEVM.IR.Auto.Remote.Local

/-! A pure path keeps the complete surrounding journal, memory and
observation prefix. On exhaustion use the outer rollback anchor. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 800000

variable {σ : Type} {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {pc after g : Nat} {xs ws ys : List Nat} {t : Storage.State}
  {prog : DSL.Fixed.Flow (Result σ)} {transport : Transport}

theorem Through.path (tail : Through j f held transport after ys ws t)
    (steps : EVM.Path (j.ledger.code f.codeAt) (World.Pure.input f)
      ⟨pc,xs,payload ws⟩ g ⟨after,ys,payload ws⟩) : Through j f held transport pc xs ws t := by
  intro p h staged
  have path : EVM.Path (image p) (World.Pure.input p.env) p.cpu g ⟨after,ys,payload ws⟩ := by
    rw [h.code,h.input,h.cpu]
    exact steps
  by_cases paid : g ≤ p.env.gas
  · rw [eval_pure path paid]
    refine tail (next p g ⟨after,ys,payload ws⟩ p.journal) ⟨?_,h.depth,h.ledger,h.slots,rfl⟩ staged
    unfold next
    rw [h.env]
  · rw [pure_short path (Nat.lt_of_not_le paid)]
    exact transport.low _

def pending (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) : Transport :=
  ⟨j,fun obs out => Handles j f held Q obs prog out,fun _ => .exhausted⟩

theorem At.path (tail : At j f held Q after ys ws t prog)
    (steps : EVM.Path (j.ledger.code f.codeAt) (World.Pure.input f)
      ⟨pc,xs,payload ws⟩ g ⟨after,ys,payload ws⟩) : At j f held Q pc xs ws t prog :=
  Through.path (transport := pending j f held Q prog) tail steps

end FormalEVM.IR.Auto.FrameProof.Remote
