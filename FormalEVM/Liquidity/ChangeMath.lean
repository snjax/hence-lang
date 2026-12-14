import FormalEVM.Liquidity.Change

namespace FormalEVM.Liquidity.Change
open EVM DSL.Examples.Liquidity

set_option maxRecDepth 16000

theorem supplyCeiling {total : Nat} (cap : total ≤ 10^36) :
    (read 15 (code.drop 956) + modulus - total) % modulus = 10^36 - total := by
  have value : read 15 (code.drop 956) = 10^36 := by decide +kernel
  rw [value,show 10^36 + modulus - total = (10^36 - total) + modulus by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by unfold modulus; omega)]

theorem payment {x m total : Nat} (bound : x ≤ 10^24) (cap : total ≤ 10^36)
    (pos : 0 < total) (fits : m ≤ 10^36 - total) :
    (((total + m*x % modulus) % modulus + modulus - 1) % modulus) / total =
      charge x m total := by
  have prod := Nat.mul_le_mul bound (show m ≤ 10^36 by omega)
  have fits1 : x*m < modulus := by unfold modulus; omega
  have fits2 : total + x*m < modulus := by unfold modulus; omega
  rw [Nat.mul_comm m x,Nat.mod_eq_of_lt fits1,Nat.mod_eq_of_lt fits2,
      show total + x*m + modulus - 1 = (x*m + total - 1) + modulus by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem withdrawn {x m total : Nat} (bound : x ≤ 10^24) (cap : total ≤ 10^36)
    (fits : m ≤ total) : (m*x % modulus) / total = payout x m total := by
  have prod := Nat.mul_le_mul bound (Nat.le_trans fits cap)
  rw [Nat.mul_comm m x,Nat.mod_eq_of_lt (by unfold modulus; omega)]
  rfl

theorem validLimit (a b lim : Nat) :
    (flag (a ||| b = 0) ||| flag (b < lim)) = 0 ↔ lim ≤ b ∧ 0 < a + b := by
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero]
  omega

end FormalEVM.Liquidity.Change
