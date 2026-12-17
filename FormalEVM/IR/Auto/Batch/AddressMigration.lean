import FormalEVM.IR.Auto.Batch.AddressExtension
import FormalEVM.IR.Auto.Batch.Migration

namespace FormalEVM.IR.Auto.Batch.Timed
open EVM FrameProof

/- A table is one named field, but occupies 2^160 consecutive slots. The
   published obligation compares every slot and the actual source names.
   The scalar migration lemma only needs a list of the correct length. -/
variable {α β : Type} {left : α → List Nat} {right : β → List Nat}
    {P : α → Prop} {Q : β → Prop} {extend : α → β} {prev next : List String}

structure AddressMigration (prev next : List String) (left : α → List Nat)
    (right : β → List Nat) (P : α → Prop) (Q : β → Prop) (extend : α → β) : Prop where
  names : AddressTail.retains prev next = true
  width : ∀ a, (left a).length = prev.length + (2^160 - 1) ∧ (left a).length ≤ modulus
  slots : ∀ a, right (extend a) = left a
  preserves : ∀ a, Words left a → P a → Q (extend a)

theorem AddressMigration.extension (m : AddressMigration prev next left right P Q extend) :
    Extension (List.replicate (prev.length + (2^160 - 1)) "")
      (List.replicate (prev.length + (2^160 - 1)) "") left right P Q extend := by
  refine ⟨by rw [List.take_length], ?_, ?_, m.preserves⟩
  · intro a
    rw [m.slots, List.length_replicate]
    exact ⟨(m.width a).1, (m.width a).1, (m.width a).2⟩
  · intro a
    rw [Nat.sub_self, List.replicate_zero, List.append_nil, m.slots]

end FormalEVM.IR.Auto.Batch.Timed
