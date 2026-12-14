import FormalEVM.Proof.Arithmetic

namespace FormalEVM.Exchange.Proportion
open EVM

/-- The checked arithmetic common to the funded branch of addLiquidity
    and removeLiquidity. Both require n > 0 before computing the products.
    The adjustment is 1 when adding and 0 when removing liquidity. -/
def spec (x y n d bonus : Nat) : Option (Nat × Nat) :=
  if 0 < n ∧ 0 < d ∧ n*x < modulus ∧ n*y < modulus ∧ n*x/d+bonus < modulus then
    some (n*x/d+bonus, n*y/d)
  else none

def addLiquidity (reserve shares value eth : Nat) := spec reserve shares value eth 1
def removeLiquidity (eth reserve amount shares : Nat) := spec eth reserve amount shares 0

theorem addLiquidity_eq (reserve shares value eth : Nat) :
    addLiquidity reserve shares value eth =
      if 0 < value ∧ 0 < eth ∧ value*reserve < modulus ∧ value*shares < modulus ∧
        value*reserve/eth+1 < modulus then
        some (value*reserve/eth+1, value*shares/eth)
      else none := rfl

theorem removeLiquidity_eq (eth reserve amount shares : Nat) :
    removeLiquidity eth reserve amount shares =
      if 0 < amount ∧ 0 < shares ∧ amount*eth < modulus ∧ amount*reserve < modulus then
        some (amount*eth/shares, amount*reserve/shares)
      else none := by
  unfold removeLiquidity spec
  by_cases fit : amount*eth < modulus
  · have next := Nat.lt_of_le_of_lt (Nat.div_le_self (amount*eth) shares) fit
    simp [fit,next]
  · simp [fit]

/-- Division by n recovers the other factor exactly if the product fits. -/
private theorem mulFits (x : Nat) {n : Nat} (pos : 0 < n) :
    (n*x % modulus)/n = x ↔ n*x < modulus := by
  constructor
  · intro eq
    have h := Nat.div_mul_le_self (n*x % modulus) n
    rw [eq,Nat.mul_comm x] at h
    exact Nat.lt_of_le_of_lt h (Nat.mod_lt _ (by decide))
  · intro fit
    rw [Nat.mod_eq_of_lt fit,Nat.mul_div_cancel_left _ pos]

private theorem addFits {q bonus : Nat} (word : q < modulus) (inc : bonus < modulus) :
    ¬(q+bonus)%modulus < bonus ↔ q+bonus < modulus := by
  by_cases fit : q+bonus < modulus
  · rw [Nat.mod_eq_of_lt fit]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

/-- Jump condition normalized into independent tests, without requiring
    an a priori bound on any product. -/
def passes (x y n d bonus : Nat) : Prop :=
  let a := n*x % modulus
  let b := n*y % modulus
  n ≠ 0 ∧ d ≠ 0 ∧ a/n = x ∧ b/n = y ∧ ¬(a/d+bonus)%modulus < bonus

theorem pass_iff (x y n d bonus : Nat) (inc : bonus < modulus) :
    passes x y n d bonus ↔
    0 < n ∧ 0 < d ∧ n*x < modulus ∧ n*y < modulus ∧ n*x/d+bonus < modulus := by
  unfold passes
  by_cases pos : 0 < n
  · have bound := Nat.lt_of_le_of_lt (Nat.div_le_self (n*x % modulus) d) (Nat.mod_lt _ (by decide))
    simp only [mulFits _ pos,addFits bound inc,Nat.pos_iff_ne_zero]
    by_cases fit : n*x < modulus
    · rw [Nat.mod_eq_of_lt fit]
    · simp [fit]
  · simp [Nat.eq_zero_of_not_pos pos]

theorem correct {x y n d bonus bad : Nat} (inc : bonus < modulus)
    (guard : bad = 0 ↔ passes x y n d bonus) :
    spec x y n d bonus =
    if bad = 0 then some (((n*x%modulus)/d+bonus)%modulus, (n*y%modulus)/d) else none := by
  rw [pass_iff _ _ _ _ _ inc] at guard
  unfold spec
  by_cases ok : bad = 0
  · have bounds := guard.mp ok
    rw [ite_eq_left bounds,ite_eq_left ok,Nat.mod_eq_of_lt bounds.2.2.1,
        Nat.mod_eq_of_lt bounds.2.2.2.1,Nat.mod_eq_of_lt bounds.2.2.2.2]
  · rw [ite_eq_right (mt guard.mpr ok),ite_eq_right ok]

end FormalEVM.Exchange.Proportion
