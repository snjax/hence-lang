import FormalEVM.EVM.Machine
import FormalEVM.DSL.Examples.V1Math

namespace FormalEVM.V1
open EVM DSL.Examples.V1

/-- First reserve in the low half. The supply bound on the two backing
    Tokens is stronger than the condition needed to unpack this slot. -/
def packedReserves (a b : Nat) := a + b * 2^128

theorem unpackHigh {a : Nat} (b : Nat) (ha : a < 2^128) :
    packedReserves a b >>> 128 = b := by
  rw [packedReserves,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (by decide +kernel),
    Nat.div_eq_of_lt ha,Nat.zero_add]

theorem unpackLow {a : Nat} (b : Nat) (ha : a < 2^128) :
    ((packedReserves a b <<< 128) % modulus) >>> 128 = a := by
  have small := Nat.mul_lt_mul_of_pos_right ha (by decide +kernel : 0 < 2^128)
  rw [packedReserves,Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_assoc b,
    show 2^128 * 2^128 = modulus by decide +kernel, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (by decide +kernel)]

namespace Quote

/-- At and beyond this threshold exact input rounds to the same price
    for every pair of positive reserves backed by the fixed-supply tokens. -/
abbrev cap : Nat := 2^161

def clipped (dx : Nat) := if dx >>> 161 = 0 then dx else cap

variable {x y dx dy : Nat}

theorem saturated (hx : 0 < x) (bx : x ≤ 10^24) (by' : y ≤ 10^24) (huge : cap ≤ dx) :
    exactIn x y dx = y-1 := by
  by_cases hy : y = 0
  · simp [hy,exactIn]
  have upper := input_bound hx (Nat.pos_of_ne_zero hy) dx
  have small : 1000 * x * (y - 1) ≤ v1NetPermille * dx :=
    Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1000 bx)
      (show y - 1 ≤ 10^24 by omega))
      (Nat.le_trans (by decide +kernel : 1000 * 10^24 * 10^24 ≤ v1NetPermille * cap)
        (Nat.mul_le_mul_left _ huge))
  have lower : y - 1 ≤ exactIn x y dx := by
    rw [input_optimal hx,Nat.add_mul]
    conv => rhs; rw [← Nat.sub_one_add_one hy,Nat.mul_add,Nat.mul_one]
    omega
  omega

theorem clipped_le (dx : Nat) : clipped dx ≤ cap := by
  unfold clipped
  split
  next h =>
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at h
    unfold cap; omega
  · exact Nat.le_refl _

theorem clipped_price (hx : 0 < x) (bx : x ≤ 10^24) (by' : y ≤ 10^24) (dx : Nat) :
    exactIn x y (clipped dx) = exactIn x y dx := by
  unfold clipped
  split
  · rfl
  next h =>
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at h
    rw [saturated hx bx by' (Nat.le_refl cap),saturated hx bx by' (by unfold cap; omega : cap ≤ dx)]

theorem input_word (bx : x ≤ 10^24) (by' : y ≤ 10^24) (small : dx ≤ cap) :
    ((v1NetPermille * dx % modulus) * y % modulus) /
      ((1000 * x % modulus + v1NetPermille * dx % modulus) % modulus) = exactIn x y dx := by
  have M : modulus = 2^256 := rfl
  have C : cap = 2^161 := rfl
  have fits : v1NetPermille * dx * y < modulus :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left v1NetPermille small) by') (by decide +kernel)
  rw [Nat.mod_eq_of_lt (show v1NetPermille * dx < modulus by omega),Nat.mod_eq_of_lt fits,
      Nat.mod_eq_of_lt (show 1000 * x < modulus by omega),
      Nat.mod_eq_of_lt (show 1000 * x + v1NetPermille * dx < modulus by omega)]
  rfl

theorem output_word (bx : x ≤ 10^24) (by' : y ≤ 10^24) (valid : dy < y) :
    (1 + ((1000 * (x * dy % modulus) % modulus) /
      (v1NetPermille * ((y + modulus - dy) % modulus) % modulus))) % modulus = exactOut x y dy := by
  have M : modulus = 2^256 := rfl
  have fits := Nat.mul_le_mul bx (show dy ≤ 10^24 by omega)
  have num : 1000 * (x * dy) < modulus := by omega
  have den : v1NetPermille * (y - dy) < modulus := by omega
  have price := Nat.div_le_self (1000 * (x * dy)) (v1NetPermille * (y - dy))
  rw [show y + modulus - dy = y - dy + modulus by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (show y - dy < modulus by omega),Nat.mod_eq_of_lt den,
    Nat.mod_eq_of_lt (show x * dy < modulus by omega),Nat.mod_eq_of_lt num,
    Nat.mod_eq_of_lt (by omega),Nat.add_comm,← Nat.mul_assoc]
  rfl

end Quote
end FormalEVM.V1
