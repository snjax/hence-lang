import FormalEVM.Proof.Account.Reachable

namespace FormalEVM.Proof.Account
open World World.Execution
set_option maxRecDepth 6000

/-- Every accepted input, in its original order, can be sent as an
    independent cold request with a fixed frame budget. Replaying the
    stream must reproduce *every* persistent word at *every* address.
    A different gas bill, transient journal or refund is allowed. -/
def Reproducible (bound : Nat) (target : Address) (rt : Bytes) (slot u : String)
    (j : State) (ys : List (Nat × Nat)) (final : State) (last : DSL.State) : Prop :=
  ∀ gas, bound ≤ gas → ∃ receipts after,
    Delivered j target u gas ys receipts after ∧
    Linked target rt slot after last ∧
    after.ledger.state.current = final.ledger.state.current

variable {c d : DSL.Contract} {rt rt' : Bytes} {prices : Prices} {init : Bytes}
    {intrinsic paid fee bound : Nat} {slot v u : String} {target : Address}
    {j final : State} {z last : DSL.State} {e : DSL.Expr} {g : Bool}
    {ys : List (Nat × Nat)}

/-- Equality on the account region follows from the common DSL state.
    All other persistent words follow from the frame property, including
    words in any address range reserved for future fields. -/
theorem Linked.reproduce (link : Linked target rt slot j z)
    (pkg : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Account.Shape c slot v u e g)
    (history : DSL.Account.Committed c u z ys last)
    (goal : Linked target rt' slot final last)
    (outside : ∀ addr k, addr ≠ target ∨ 2^160 ≤ k →
      final.ledger.state.current addr k = j.ledger.state.current addr k) :
    Reproducible (22113+prices.updateCost+fee) target rt slot u j ys final last := by
  intro gas budget
  obtain ⟨diff,model⟩ := pkg.proofs shape
  obtain ⟨receipts,after,done,post⟩ := link.replay pkg.closedABI model shape diff budget history
  have direct : ∀ i ∈ ys.map (encoded target u gas), Direct target i.frame := by
    intro i mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,ran,audit,_⟩ := link.history pkg.closedABI model direct
  cases Option.some.inj (ran.symm.trans done.1)
  refine ⟨receipts,after,done,post,?_⟩
  funext a k
  by_cases same : a = target
  · subst a
    by_cases small : k < 2^160
    · exact (post.rep _ small).1.trans (goal.rep _ small).1.symm
    · have away := Or.inr (a := target ≠ target) (Nat.le_of_not_lt small)
      exact (Timeline.outside audit direct _ _ away).trans (outside _ _ away).symm
  · exact (Timeline.outside audit direct _ k (.inl same)).trans (outside _ _ (.inl same)).symm

end FormalEVM.Proof.Account
