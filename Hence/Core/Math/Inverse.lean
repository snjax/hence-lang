import Hence.Core.Math.Basic

/-!
Division by a constant without `DIV`. A number that `d` divides is `d` times its quotient, so its
product with the inverse of `d` is the quotient. Modulo `2^256` only odd numbers have an inverse.
Code for `d = o*2^k` shifts by `k` first and multiplies by the inverse of `o`.
-/
namespace Hence.Core.Math.Inverse

variable {m i o p d v y : Nat}

/-- `i` is the inverse of `o` modulo `m`, and `d = o*p` divides `v`. The word `y` holds `v/p`,
as far as it fits. Then the product with `i` is the exact quotient. -/
theorem exact (inv : o*i % m = 1) (split : o*p = d) (pos : 0 < p) (whole : v % d = 0) (hy : y % m = v/p % m) :
    i*y % m = v/d % m := by
  have parts : v/p = o*(v/d) := by
    subst split
    obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero whole
    by_cases z : o = 0
    · subst z; simp
    rw [Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero z) pos),Nat.mul_comm o p,Nat.mul_assoc,
      Nat.mul_div_cancel_left _ pos]
  rw [← Nat.mul_mod_mod,hy,Nat.mul_mod_mod,parts,← Nat.mul_assoc,Nat.mul_comm i,← Nat.mod_mul_mod,inv,Nat.one_mul]

/-- The upper bits come from a second word `a`, the lower ones from `v % m`. -/
theorem join {f a c n : Nat} (pos : 0 < p) (hf : f = 2^n) (hm : f*p = m) (hc : c = v % m) (ha : a % p = v/m % p) :
    (f*a % m ||| c/p) % m = v/p % m := by
  subst hf hm hc
  have low : v % (2^n*p) / p < 2^n := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos n) pos))
  have q : v/p = v % (2^n*p) / p + 2^n*(v/(2^n*p)) := by
    conv => lhs; rw [show v = v % (2^n*p) + 2^n*(v/(2^n*p))*p by have := Nat.mod_add_div v (2^n*p); grind]
    exact Nat.add_mul_div_right _ _ pos
  rw [Nat.mul_mod_mul_left,ha,← Nat.two_pow_add_eq_or_of_lt low,q,Nat.add_comm (v % (2^n*p) / p),
    ← Nat.mul_mod_mul_left,Nat.mod_add_mod]

/-- A dividend without its remainder. -/
theorem rounded {n r : Nat} (h : r = n % d) : (n-r) % d = 0 ∧ (n-r)/d = n/d := by
  subst h
  by_cases z : d = 0
  · subst z; simp
  have e : n - n%d = d*(n/d) := by have := Nat.div_add_mod n d; omega
  exact ⟨by rw [e]; exact Nat.mul_mod_right _ _,by rw [e]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero z)⟩

/-- The high word of a dividend without its remainder. -/
theorem high {n r : Nat} (le : r ≤ n % m) : (n-r)/m = n/m := by
  by_cases z : m = 0
  · subst z; simp
  have := Nat.div_add_mod n m
  rw [show n - r = (n%m - r) + m*(n/m) by omega,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero z),
    Nat.div_eq_of_lt (by have := Nat.mod_lt n (Nat.pos_of_ne_zero z); omega),Nat.zero_add]

theorem high_borrow {n r : Nat} (lt : n % m < r) (le : r ≤ n) (small : r ≤ m) : (n-r)/m = n/m - 1 := by
  have pos : 0 < m := by omega
  have e := Nat.div_add_mod n m
  have one : 0 < n/m := by
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z] at e; omega
  obtain ⟨k,hk⟩ : ∃ k, n/m = k+1 := ⟨n/m-1,by omega⟩
  rw [hk,Nat.mul_succ] at e
  rw [hk,show n - r = (n%m + m - r) + m*k by omega,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt (by omega)]
  omega

theorem high_pos {n r : Nat} (lt : n % m < r) (le : r ≤ n) : 1 ≤ n/m := by
  refine Nat.pos_of_ne_zero fun z => ?_
  have e := Nat.div_add_mod n m
  rw [z] at e; omega

/-- `c` is what a longer number leaves for each unit of its high word. -/
theorem radix {n c : Nat} (hc : m % d = c) : (n/m*c % d + n%m % d) % d = n % d := by
  subst hc
  conv => rhs; rw [← Nat.div_add_mod n m]
  rw [Nat.mul_mod_mod,Nat.mul_comm (n/m),← Nat.add_mod]

end Hence.Core.Math.Inverse
