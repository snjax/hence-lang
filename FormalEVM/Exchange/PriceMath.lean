import FormalEVM.DSL.Exchange.Price
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.Exchange.Price
open EVM DSL.Exchange
set_option maxHeartbeats 800000

/-- Values at the unique conditional jump in each routine. A nonzero word
    rejects the call. Both operands are consumed only after the check. -/
structure Operands where
  bad : Nat
  a : Nat
  b : Nat

def evaluate : Exact → Nat → Nat → Nat → Operands
  | .input, x, y, n =>
    let t := swapNet*n % modulus
    let a := y*t % modulus
    let b := (t + swapScale*x % modulus) % modulus
    ⟨flag (swapScale > b/x) ||| (a/y/swapNet ^^^ n), a, b⟩
  | .output, x, y, n =>
    let a := x*(swapScale*n % modulus) % modulus
    let v := (y+modulus-n) % modulus
    let b := swapNet*v % modulus
    ⟨(swapNet ^^^ b/v) ||| (a/x/swapScale ^^^ n), a, b⟩

def result : Exact → Nat → Nat → Nat
  | .input, a, b => a/b
  | .output, a, b => (1+a/b) % modulus

/-- A positive multiplicand must survive the round trip. The zero divisor
    case is ruled out by the same equality, since EVM DIV then gives zero. -/
private theorem reverseProduct {n k : Nat} (pos : 0 < n) :
    (n*k % modulus) / k = n ↔ 0 < k ∧ n*k < modulus := by
  by_cases good : 0 < k
  · constructor
    · intro eq
      have le := Nat.div_mul_le_self (n*k % modulus) k
      rw [eq] at le
      exact ⟨good,Nat.lt_of_le_of_lt le (Nat.mod_lt _ (by decide))⟩
    · rintro ⟨_,small⟩
      rw [Nat.mod_eq_of_lt small,Nat.mul_div_cancel _ good]
  · simp [Nat.eq_zero_of_not_pos good,Nat.ne_of_lt pos]

/-- Once t is known to fit, a wrapped sum is strictly below the scaled reserve,
    even if the multiplication itself wrapped more than once. -/
private theorem sumGuard {x t : Nat} (small : t < modulus) :
    ¬ swapScale > ((x*swapScale+t)%modulus)/x ↔ 0 < x ∧ x*swapScale+t < modulus := by
  by_cases good : 0 < x
  · rw [Nat.not_lt,Nat.le_div_iff_mul_le good,Nat.mul_comm swapScale]
    constructor
    · intro le
      refine ⟨good,?_⟩
      apply Classical.byContradiction
      intro large
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt large)] at le
      have := Nat.le_trans le (Nat.mod_le _ _)
      omega
    · rintro ⟨_,fit⟩
      rw [Nat.mod_eq_of_lt fit]
      omega
  · simp [Nat.eq_zero_of_not_pos good]

private theorem input (x y n : Nat) (pos : 0 < n) :
    let q := evaluate .input x y n
    price .input x y n = if q.bad = 0 then .success (result .input q.a q.b) else .failure .empty := by
  have eq : (y*(swapNet*n%modulus))%modulus = n*swapNet*y%modulus := by
    rw [Nat.mul_mod_mod,Nat.mul_comm swapNet,Nat.mul_comm y]
  have sum : (swapNet*n%modulus + swapScale*x%modulus)%modulus = (x*swapScale+n*swapNet)%modulus := by
    rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.mul_comm swapNet,Nat.mul_comm swapScale,Nat.add_comm]
  have reverse : (n*swapNet*y%modulus)/y/swapNet = n ↔ 0 < y ∧ n*swapNet*y < modulus := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm y,Nat.mul_assoc,reverseProduct pos]
    simp
  simp only [evaluate,price,result,eq,sum,Nat.or_eq_zero_iff,Proof.flag_zero,Proof.xor_zero,reverse]
  by_cases fit : 0 < y ∧ n*swapNet*y < modulus
  · have small := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right (n*swapNet) fit.1) fit.2
    simp only [sumGuard small]
    by_cases tail : 0 < x ∧ x*swapScale+n*swapNet < modulus
    · rw [ite_eq_left ⟨tail.1,fit.1,fit.2,tail.2⟩,ite_eq_left ⟨tail,fit⟩,
        Nat.mod_eq_of_lt fit.2,Nat.mod_eq_of_lt tail.2]
    · rw [ite_eq_right (fun p => tail ⟨p.1,p.2.2.2⟩),ite_eq_right (fun p => tail p.1)]
  · rw [ite_eq_right (fun p => fit ⟨p.2.1,p.2.2.1⟩),ite_eq_right (fun p => fit p.2)]

/-- The numerator bound limits n. A wrapped subtraction would therefore
    give a value too large to multiply by the net input factor. -/
private theorem difference {x y n : Nat} (fitY : y < modulus)
    (hx : 0 < x) (small : x*n*swapScale < modulus) :
    let v := (y+modulus-n) % modulus
    0 < v ∧ swapNet*v < modulus ↔ n < y ∧ (y-n)*swapNet < modulus := by
  have le := Nat.le_mul_of_pos_left n hx
  dsimp only
  by_cases lt : n ≤ y
  · rw [show y+modulus-n = y-n+modulus by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),Nat.mul_comm swapNet]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem output (x y n : Nat) (fitY : y < modulus) (pos : 0 < n ∨ 0 < x) :
    let q := evaluate .output x y n
    price .output x y n = if q.bad = 0 then .success (result .output q.a q.b) else .failure .empty := by
  have eq : x*(swapScale*n%modulus)%modulus = x*n*swapScale%modulus := by
    rw [Nat.mul_mod_mod,Nat.mul_comm swapScale,Nat.mul_assoc]
  have reverse : (x*n*swapScale%modulus)/x/swapScale = n ↔ 0 < x ∧ x*n*swapScale < modulus := by
    by_cases hn : 0 < n
    · rw [Nat.div_div_eq_div_mul,Nat.mul_comm x n,Nat.mul_assoc,reverseProduct hn]
      simp
    · simp [Nat.eq_zero_of_not_pos hn,pos.resolve_left hn]
  simp only [evaluate,price,result,eq,Nat.or_eq_zero_iff,Proof.xor_zero,reverse]
  simp only [eq_comm (a := swapNet), reverseProduct (by decide : 0 < swapNet)]
  by_cases fit : 0 < x ∧ x*n*swapScale < modulus
  · simp only [difference fitY fit.1 fit.2]
    by_cases tail : n < y ∧ (y-n)*swapNet < modulus
    · have v : (y+modulus-n)%modulus = y-n := by
        rw [show y+modulus-n = y-n+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      have plus : 1+(x*n*swapScale)/((y-n)*swapNet) < modulus := by
        have lt : 1 < (y-n)*swapNet := by omega
        have small := fit.2
        by_cases z : x*n*swapScale = 0
        · simp [z,modulus]
        have := Nat.div_lt_self (Nat.pos_of_ne_zero z) lt
        omega
      rw [ite_eq_left ⟨fit.1,tail.1,fit.2,tail.2⟩,ite_eq_left ⟨tail,fit⟩,
        v,Nat.mul_comm swapNet,Nat.mod_eq_of_lt tail.2,Nat.mod_eq_of_lt fit.2,
        Nat.mod_eq_of_lt plus,Nat.add_comm 1]
    · rw [ite_eq_right (fun p => tail ⟨p.2.1,p.2.2.2⟩),ite_eq_right (fun p => tail p.1)]
  · rw [ite_eq_right (fun p => fit ⟨p.1,p.2.2.1⟩),ite_eq_right (fun p => fit p.2)]

/-- An ABI peer may quote zero for an exact-output trade. The division
    check on the numerator then needs a positive input reserve. -/
theorem correctPeer (e : Exact) (x y n : Nat) (fitY : y < modulus)
    (pos : 0 < n ∨ e = .output ∧ 0 < x) :
    let q := evaluate e x y n
    price e x y n = if q.bad = 0 then .success (result e q.a q.b) else .failure .empty := by
  cases e with
  | input => exact input x y n (by simpa using pos)
  | output => exact output x y n fitY (by simpa using pos)

theorem correct (e : Exact) (x y n : Nat) (fitY : y < modulus) (pos : 0 < n) :
    let q := evaluate e x y n
    price e x y n = if q.bad = 0 then .success (result e q.a q.b) else .failure .empty := by
  exact correctPeer e x y n fitY (.inl pos)

end FormalEVM.Exchange.Price
