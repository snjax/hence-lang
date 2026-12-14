import FormalEVM.EVM.Machine

namespace FormalEVM.IR.Auto
open EVM

/-- The quotient comparison returns a one-bit flag. Weight it by the
    divisor itself to suppress the flag exactly at zero. -/
theorem productFits (m x y : Nat) (hm : m = modulus - 1) (hx : x < modulus) :
    (flag (m / x < y) * x) % modulus = 0 ↔ y * x < modulus := by
  subst m
  have h : 0 < modulus := by decide
  by_cases hz : x = 0
  · simp [hz, h]
  have bound := Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz) (x := y) (y := modulus - 1)
  unfold flag
  split <;> simp [Nat.mod_eq_of_lt hx, hz] <;> omega

end FormalEVM.IR.Auto
