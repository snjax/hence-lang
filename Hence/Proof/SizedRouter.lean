import Hence.Proof.Router

namespace Hence.Proof.Router
open EVM
variable {M : Type} {r : Router M} {i : Input} {m : M}

/-- CALLDATALOAD pads a short selector on the right. Only a nullary
    method whose final byte is nonzero can omit the explicit minimum. -/
def compact (selector size : Nat) : Prop := size = 4 ∧ selector % 256 ≠ 0
instance (selector size : Nat) : Decidable (compact selector size) := by unfold compact; infer_instance

def sizedFailure (selector size : Nat) (i : Input) :=
  let mismatch := selector ^^^ read 4 i.data
  if compact selector size then mismatch else flag (i.data.length < size) ||| mismatch

theorem checkSized {s len : Nat} (id : s = methodID (r.method m).toSignature.canonical)
    (size : len = 4 + 32 * (r.method m).inputs.length) :
    sizedFailure s len i = 0 ↔ r.Matches m i := by
  unfold Matches sizedFailure
  rw [← id,← size]
  dsimp only
  split
  · next compact =>
    have min : read 4 i.data = s → len ≤ i.data.length := by
      intro eq
      rw [compact.1]
      by_cases h : i.data.length < 4
      · exact (compact.2 (eq ▸ short i.data h)).elim
      · omega
    simp only [xor_zero]
    grind
  · simp only [Nat.or_eq_zero_iff, xor_zero, flag_zero, Nat.not_lt]
    grind

end Hence.Proof.Router
