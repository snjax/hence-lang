import FormalEVM.Proof.Range

namespace FormalEVM.Proof.InRange
open EVM
variable {x y a b l h r s : Nat} {e f : DSL.Expr}

private theorem splitBits (a b : Nat) : a+b = (a ^^^ b) + 2*(a &&& b) := by
  by_cases zero : a+b = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp zero
    decide
  have hi := splitBits (a >>> 1) (b >>> 1)
  rw [← Nat.shiftRight_xor_distrib, ← Nat.shiftRight_and_distrib] at hi
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one] at hi
  have lowX : (a ^^^ b)%2 = 1 ↔ ¬ (a%2 = 1 ↔ b%2 = 1) := Nat.xor_mod_two_eq_one
  have lowA : (a &&& b)%2 = 1 ↔ a%2 = 1 ∧ b%2 = 1 := Nat.and_mod_two_eq_one
  omega
termination_by a+b
decreasing_by simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

theorem average (u : InRange x y e l h a) (v : InRange x y f r s b) :
    InRange x y (.div (.add e f) (.lit 2)) ((l+r)/2) ((h+s)/2)
      ((((a ^^^ b) >>> 1) + (b &&& a))%modulus) := by
  have split := splitBits a b
  have left := u.fits
  have right := v.fits
  have upper : (a+b)/2 ≤ (h+s)/2 := Nat.div_le_div_right (Nat.add_le_add u.upper v.upper)
  rw [Nat.and_comm b a, Nat.shiftRight_eq_div_pow,Nat.pow_one,
      show (a ^^^ b)/2 + (a &&& b) = (a+b)/2 by omega, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by simp [DSL.Expr.eval,u.meaning,v.meaning],
    Nat.div_le_div_right (Nat.add_le_add u.lower v.lower), upper, by omega⟩

/-- Divide after adding two full-width words. Test the remainder carry
    without materializing the potentially 257-bit sum of the remainders. -/
theorem sumDiv (u : InRange x y e l h a) (v : InRange x y f r s b)
    (d : Nat) (safe : 1 < d ∧ d < modulus) :
    InRange x y (.div (.add e f) (.lit d)) ((l+r)/d) ((h+s)/d)
      ((a/d + (b/d + flag (((d-1+modulus-(if d = 0 then 0 else a%d))%modulus)
        < (if d = 0 then 0 else b%d)))%modulus)%modulus) := by
  have pos : 0 < d := by omega
  have left := u.fits
  have right := v.fits
  have fits : (h+s)/d < modulus := Nat.lt_of_le_of_lt
    (Nat.div_le_div_left (by omega : 2 ≤ d) (by decide)) (by omega)
  have upper : (a+b)/d ≤ (h+s)/d := Nat.div_le_div_right (Nat.add_le_add u.upper v.upper)
  have small := Nat.lt_of_le_of_lt upper fits
  have rem := Nat.mod_lt a pos
  have carry : flag (((d-1+modulus-(if d = 0 then 0 else a%d))%modulus)
        < (if d = 0 then 0 else b%d)) = if d ≤ a%d + b%d then 1 else 0 := by
    simp only [ite_eq_right (Nat.ne_of_gt pos), flag]
    rw [show d-1+modulus-a%d = d-1-a%d+modulus by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    split <;> split <;> omega
  have eq := Nat.add_div (a := a) (b := b) pos
  rw [Nat.add_assoc] at eq
  have tailBound := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (eq ▸ small : a / d + (b / d + (if d ≤ a%d + b%d then 1 else 0)) < modulus)
  rw [carry, Nat.mod_eq_of_lt tailBound, ← eq, Nat.mod_eq_of_lt small]
  exact ⟨by simp [DSL.Expr.eval,u.meaning,v.meaning,Nat.ne_of_gt pos],
    Nat.div_le_div_right (Nat.add_le_add u.lower v.lower),upper,fits⟩

end FormalEVM.Proof.InRange
