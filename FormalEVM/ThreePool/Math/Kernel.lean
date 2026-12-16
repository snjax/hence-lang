import FormalEVM.IR.Auto.Kernel
import FormalEVM.ThreePool.Math

/-! Turn either validated solver schedule into the same call interface.
The checker supplies the entry, exit and argument layout. The returned word
is bound to the mathematical model for every possible four-word input. -/
namespace FormalEVM.ThreePool.Math
open EVM IR.Auto.FrameProof IR.Checked

variable {c : Bytes} {pc start reject : Nat} {test : LoopTest} {bill : LoopCost}

/-- Reserves are already scaled, with amplification in the fourth word. -/
abbrev invariantKernel (valid : ValidLoop test bill) (ok : checkD c pc start reject test = true)
    (price : Option {n : Nat // ∀ b a, gasD pc start reject b a bill ≤ n} := none) : Kernel where
  code := c
  pc := pc
  reject := reject
  arity := 4
  reserve := 25
  apply
    | [x,y,z,a] => DSL.ThreePool.Math.getD ⟨x,y,z⟩ a
    | _ => none
  limit := price.map Subtype.val
  certified := by
    intro i m tail ret args target room size words _
    rcases args with _|⟨x,_|⟨y,_|⟨z,_|⟨a,_|⟨_,_⟩⟩⟩⟩⟩ <;> try (simp at size; done)
    simp only [words_cons, words_nil, and_true] at words
    obtain ⟨wx,wy,wz,wa⟩ := words
    refine ⟨_,?_,runDWith (b := ⟨x,y,z⟩) valid ok target room ⟨wx,wy,wz⟩ wa⟩
    cases price with
    | none => exact KernelBudget.unknown
    | some q => exact KernelBudget.known (q.property ⟨x,y,z⟩ a)

/-- The two retained reserves keep their order in the original pool. -/
abbrev reserveKernel (valid : ValidLoop test bill) (ok : checkY c pc reject test = true)
    (price : Option {n : Nat // ∀ x z a d, gasY pc reject x z a d bill ≤ n} := none) : Kernel where
  code := c
  pc := pc
  reject := reject
  arity := 4
  reserve := 25
  apply
    | [x,z,a,d] => DSL.ThreePool.Math.solveY x z a d
    | _ => none
  limit := price.map Subtype.val
  certified := by
    intro i m tail ret args target room size words _
    rcases args with _|⟨x,_|⟨z,_|⟨a,_|⟨d,_|⟨_,_⟩⟩⟩⟩⟩ <;> try (simp at size; done)
    simp only [words_cons, words_nil, and_true] at words
    obtain ⟨wx,wz,wa,wd⟩ := words
    refine ⟨_,?_,runYWith valid ok target room wx wz wa wd⟩
    cases price with
    | none => exact KernelBudget.unknown
    | some q => exact KernelBudget.known (q.property x z a d)

end FormalEVM.ThreePool.Math
