import FormalEVM.Liquidity.Layout

namespace FormalEVM.Liquidity.Commit
open EVM
open V1 (packedReserves)

variable {x y a b : Nat}

/-- One 256-bit ADD updates both reserves. The new component bounds
    rule out both a carry into the high half and a wrap of that half. -/
theorem addReserves (left : x + a < 2^128) (right : y + b < 2^128) :
    (packedReserves a b + packedReserves x y) % modulus =
    packedReserves (x + a) (y + b) := by
  unfold packedReserves modulus
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem deduct {t m : Nat} (fits : t < modulus) (ok : m ≤ t) :
    (t + modulus - m) % modulus = t - m := by
  rw [show t + modulus - m = t - m + modulus by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- Each withdrawal is solvent in its own asset. Packed subtraction
    therefore borrows from neither the other asset nor bit 256. -/
theorem subReserves (hx : x < 2^128) (hy : y < 2^128)
    (left : a ≤ x) (right : b ≤ y) :
    (packedReserves x y + modulus - packedReserves a b) % modulus =
    packedReserves (x - a) (y - b) := by
  unfold packedReserves
  rw [deduct (by unfold modulus; omega) (by omega)]
  omega

end FormalEVM.Liquidity.Commit
