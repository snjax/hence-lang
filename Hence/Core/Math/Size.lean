import Hence.Core.Math.Reify

/-!
How large a number can be whose power is at most a polynomial of smaller degree in this number itself.

From `x^4 ≤ (a+x)*c` and limits for `a` and `c` follows a limit for `x`. If `R+1` exceeds the polynomial at
`R+1`, so does every greater number, because no term of the polynomial grows as fast as the power.
-/
namespace Hence.Core.Math.Poly

/-- Beyond `b` a polynomial grows at most as fast as a power of at least its length. -/
theorem slower {b x : Nat} (le : b ≤ x) : ∀ (p : List Nat) (k : Nat), p.length ≤ k → eval p x * b^k ≤ eval p b * x^k
  | [], _, _ => by simp [eval]
  | c :: p, 0, h => by simp at h
  | c :: p, k+1, h => by
    have rest := slower le p k (by simpa using h)
    have first : c * b^(k+1) ≤ c * x^(k+1) := Nat.mul_le_mul_left c (Nat.pow_le_pow_left le (k+1))
    have last : x * eval p x * b^(k+1) ≤ b * eval p b * x^(k+1) := calc
      x * eval p x * b^(k+1) = x*b * (eval p x * b^k) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ x*b * (eval p b * x^k) := Nat.mul_le_mul_left _ rest
      _ = b * eval p b * x^(k+1) := by rw [Nat.pow_succ]; ac_rfl
    simp only [eval,Nat.add_mul]
    exact Nat.add_le_add first last

/-- `r` is a limit for every number whose power `k` is at most `p`. -/
def limits (p : List Nat) (k r : Nat) : Bool := Nat.ble p.length k && Nat.blt (eval p (r+1)) ((r+1)^k)

theorem size {p : List Nat} {x k b r : Nat} (h : x^k ≤ b) (le : b ≤ eval p x) (e : limits p k r = true) : x ≤ r := by
  simp only [limits,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at e
  refine Nat.le_of_not_lt fun g => ?_
  have pos : 0 < x^k := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le r) g)
  have one := Nat.le_trans (Nat.mul_le_mul_right ((r+1)^k) (Nat.le_trans h le)) (slower g p k e.1)
  rw [Nat.mul_comm] at one
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right one pos) e.2)

/-! The polynomial of a term, from limits for the parts without `x`. -/

theorem of_limit {a n x : Nat} (h : a ≤ n) : a ≤ eval [n] x := by simpa [eval] using h
theorem of_self {x : Nat} : x ≤ eval [0,1] x := by simp [eval]
theorem of_add {a b x : Nat} {p q : List Nat} (h : a ≤ eval p x) (g : b ≤ eval q x) : a+b ≤ eval (add p q) x :=
  eval_add p q x ▸ Nat.add_le_add h g
theorem of_mul {a b x : Nat} {p q : List Nat} (h : a ≤ eval p x) (g : b ≤ eval q x) : a*b ≤ eval (mul p q) x :=
  eval_mul p q x ▸ Nat.mul_le_mul h g
theorem of_power {a x : Nat} {p : List Nat} (h : a ≤ eval p x) (n : Nat) : a^n ≤ eval (power p n) x :=
  eval_power p n x ▸ Nat.pow_le_pow_left h n
theorem of_less {a b x : Nat} {p : List Nat} (h : a ≤ eval p x) : a-b ≤ eval p x := Nat.le_trans (Nat.sub_le a b) h
theorem of_part {a b x : Nat} {p : List Nat} (h : a ≤ eval p x) : a/b ≤ eval p x := Nat.le_trans (Nat.div_le_self a b) h

end Hence.Core.Math.Poly
