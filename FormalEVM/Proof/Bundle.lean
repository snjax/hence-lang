import FormalEVM.Proof.Bundle.Link
import FormalEVM.Proof.Bundle.Network

/-! Small proof scripts for closed deployment plans. These expand to ordinary
    Lean proofs. The generator never supplies reduction axioms. -/
namespace FormalEVM.Proof.Bundle
open World

theorem receiptsCons {sender : Address} {d : Item} {ds : List Item}
    (head : d.Receipt sender) (tail : ∀ x ∈ ds, x.Receipt sender) :
    ∀ x ∈ d::ds, x.Receipt sender := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact head
  · exact tail x h

theorem receiptsNil {sender : Address} : ∀ x ∈ ([] : List Item), x.Receipt sender := by
  intro _ h
  contradiction

/-- Check CREATE addresses and discharge constructor receipts by prior
    theorems in the local context, falling back to kernel reduction. -/
macro "certify_bundle" : tactic => `(tactic|
  (apply FormalEVM.Proof.Bundle.Valid.certify
   refine ⟨by unfold FormalEVM.Proof.Bundle.Placed; decide +kernel, ?_⟩
   repeat' first
     | exact FormalEVM.Proof.Bundle.receiptsNil
     | refine FormalEVM.Proof.Bundle.receiptsCons ?_ ?_
     | assumption
     | rfl))

/-- Membership is by position. Comparing every field, e.g. functional
    storage maps, need not be decidable. -/
macro "bind_bundle" : tactic => `(tactic|
  (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
   all_goals repeat' first
     | exact List.mem_cons_self
     | apply List.mem_cons_of_mem
     | rfl))

end FormalEVM.Proof.Bundle
