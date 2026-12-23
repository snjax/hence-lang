import Hence.Core.Math.Basic
import Hence.IR.Auto.FullMath

/-! Division as an extremal choice, and what repeated rounding can lose. -/
namespace Hence.Core.Math.Rounding

variable {n a b c d k z : Nat}

/-- Quotient rounded up, in the form that never overflows. -/
def ceil (n d : Nat) : Nat := n/d + if n%d = 0 then 0 else 1

theorem ceil_le (pos : 0 < d) : ceil n d ≤ k ↔ n ≤ k*d := by
  have e := Nat.div_add_mod n d
  have r := Nat.mod_lt n pos
  unfold ceil
  constructor
  · intro h
    have := Nat.mul_le_mul_right d h
    split at this <;> grind
  · intro h
    split
    · exact Nat.le_of_mul_le_mul_right (c := d) (by grind) pos
    · have : n/d < k := by
        rw [Nat.div_lt_iff_lt_mul pos]
        refine Nat.lt_of_le_of_ne h fun eq => ?_
        subst eq
        simp at *
      omega

/-- `max ? { z*d + b ≤ n }`. Take `b = 0` for plain division. -/
theorem floor_isMax (pos : 0 < d) (fit : b ≤ n) : IsMax (fun z => z*d + b ≤ n) ((n-b)/d) :=
  ⟨by have := Nat.div_mul_le_self (n-b) d; omega,
    fun z h => (Nat.le_div_iff_mul_le pos).mpr (by omega)⟩

/-- `min ? { n ≤ z*d + b }`. -/
theorem ceil_isMin (pos : 0 < d) : IsMin (fun z => n ≤ z*d + b) (ceil (n-b) d) :=
  ⟨by have := (ceil_le (k := ceil (n-b) d) (n := n-b) pos).mp (Nat.le_refl _); omega,
    fun z h => (ceil_le pos).mpr (by omega)⟩

theorem ceil_eq_rounded : IR.Auto.FullMath.rounded n d = ceil n d := by
  unfold IR.Auto.FullMath.rounded ceil EVM.flag
  by_cases h : n%d = 0 <;> simp [h]

/-- The unknown inside a rounded quotient. These turn rounded constraints into polynomial ones. -/
theorem le_floor (pos : 0 < d) : k ≤ n/d ↔ k*d ≤ n := Nat.le_div_iff_mul_le pos
theorem floor_le (pos : 0 < d) : n/d ≤ k ↔ n < (k+1)*d := by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos]

/-- Successive floors compose without loss, and so do successive ceilings. -/
theorem floor_floor : n/a/b = n/(a*b) := Nat.div_div_eq_div_mul n a b
theorem ceil_ceil (ha : 0 < a) (hb : 0 < b) : ceil (ceil n a) b = ceil n (a*b) := by
  apply Nat.le_antisymm
  · rw [ceil_le hb,ceil_le ha]
    have := (ceil_le (n := n) (k := ceil n (a*b)) (Nat.mul_pos ha hb)).mp (Nat.le_refl _)
    rwa [Nat.mul_assoc,Nat.mul_comm b a]
  · rw [ceil_le (Nat.mul_pos ha hb)]
    have h := (ceil_le (n := ceil n a) (k := ceil (ceil n a) b) hb).mp (Nat.le_refl _)
    have := (ceil_le ha).mp h
    rwa [Nat.mul_assoc,Nat.mul_comm b a] at this

/-- A product between two floors loses less than `b/c + 1` compared with one exact quotient. -/
theorem floor_product (ha : 0 < a) (hc : 0 < c) :
    n/a*b/c ≤ n*b/(a*c) ∧ n*b < (n/a*b/c + 1)*(a*c) + a*b := by
  constructor
  · rw [← Nat.div_div_eq_div_mul]
    refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le ha).mpr ?_)
    have := Nat.mul_le_mul_right b (Nat.div_mul_le_self n a)
    grind
  · have h := Nat.lt_mul_div_succ n ha
    have g := Nat.lt_mul_div_succ (n/a*b) hc
    generalize n/a = u at *
    generalize u*b/c = v at *
    have h := Nat.mul_le_mul_right b (Nat.le_of_lt h)
    have g := Nat.mul_lt_mul_of_pos_left g ha
    grind

end Hence.Core.Math.Rounding
