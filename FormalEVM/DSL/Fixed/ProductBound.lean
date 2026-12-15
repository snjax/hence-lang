import FormalEVM.DSL.Fixed.CheckedMax

namespace FormalEVM.DSL.Checked

/-- The actual product cannot decrease. The entire feasible interval under
    the scaled constraint ends exactly at the paid amount, even when x = 0. -/
def ProductBound (x y amount paid xNext yNext fee scale : Nat) : Prop :=
  x * y ≤ xNext * yNext ∧
  ∀ r, (r ≤ y ∧ x * scale * y ≤ (x * scale + amount * fee) * (y - r)) ↔ r ≤ paid

theorem productBound {x y amount paid xNext yNext fee scale : Nat}
    (deposit : xNext = x + amount) (withdraw : yNext + paid = y)
    (rate : fee ≤ scale) (positive : 0 < scale)
    (denom : x * scale + amount * fee ≠ 0)
    (quote : paid = amount * fee * y / (x * scale + amount * fee)) :
    ProductBound x y amount paid xNext yNext fee scale := by
  have ok : div (amount * fee * y) (x * scale + amount * fee) = some paid := by
    rw [div, ite_eq_right denom, quote]
  have interval := div_product_iff ok
  refine ⟨Nat.le_of_mul_le_mul_left (c := scale) ?_ positive, interval⟩
  have safe := ((interval paid).mpr (Nat.le_refl _)).2
  have remaining : y - paid = yNext := by rw [← withdraw, Nat.add_sub_cancel]
  rw [remaining] at safe
  rw [← Nat.mul_assoc, Nat.mul_comm scale x, deposit, ← Nat.mul_assoc,
    Nat.mul_comm scale (x + amount), Nat.add_mul]
  have gain := Nat.add_le_add_left (Nat.mul_le_mul_left amount rate) (x * scale)
  exact Nat.le_trans safe (Nat.mul_le_mul_right yNext gain)

end FormalEVM.DSL.Checked
