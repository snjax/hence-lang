import Hence.Core.Math.Shift

/-! The loop of a long division. `r` is what is left of the dividend and `b` the divisor.
Each round takes away `e*b` for an estimate `e` of the quotient from below. -/
namespace Hence.Core.Math.Division

/-- `q` is a part of the quotient. -/
def Inv (a b q r : Nat) : Prop := a = q*b + r

/-- The rounds that remain, or more. -/
def left (b r : Nat) : Nat :=
  if r/b = 0 then 0 else if r/b = 1 then 1 else 2 + (r/b).log2/253

/-- The estimate from the leading bits of both numbers. `c` is what the divisor loses. -/
def guess (b r c : Nat) : Nat := max 1 (r/c/(b/c+1))

/-- What is left is at most the dividend. -/
theorem Inv.within {a b q r K H : Nat} (h : Inv a b q r) (most : a ≤ K) (fits : K < 2*H) : r < 2*H := by
  unfold Inv at h; omega

variable {b r c : Nat}

theorem left_le {m : Nat} (pos : 0 < b) (some_ : 0 < m) (h : r < 2^(253*m)*b) : left b r ≤ m+1 := by
  unfold left
  split
  · omega
  split
  · omega
  next zero one =>
    have x : r/b < 2^(253*m) := (Nat.div_lt_iff_lt_mul pos).mpr h
    have := (Nat.log2_lt zero).mpr x
    have : (r/b).log2/253 < m := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    omega

theorem guess_fits (pos : 0 < c) (more : b ≤ r) : guess b r c*b ≤ r := by
  unfold guess
  rcases Nat.le_total (r/c/(b/c+1)) 1 with one | big
  · rw [Nat.max_eq_left one,Nat.one_mul]; exact more
  · rw [Nat.max_eq_right big]
    have above : b ≤ c*(b/c+1) := by
      have := Nat.div_add_mod b c
      have := Nat.mod_lt b pos
      rw [Nat.mul_add]; omega
    rw [Nat.div_div_eq_div_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ above) (Nat.div_mul_le_self _ _)

/-- A round leaves little more than the divisor. -/
theorem guess_near (pos : 0 < c) (top : 2^254*c ≤ b) (more : b ≤ r) :
    2^254*(r-guess b r c*b) < 2^254*b + (r/b+1)*b := by
  have big : 0 < b := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) pos) top
  have fits := guess_fits pos more
  have least : r/c/(b/c+1) ≤ guess b r c := Nat.le_max_right _ _
  have one : r/c/(b/c+1) ≤ r/b := by
    have : r/c/(b/c+1)*b ≤ r := Nat.le_trans (Nat.mul_le_mul_right _ least) fits
    exact (Nat.le_div_iff_mul_le big).mpr this
  generalize e0 : r/c/(b/c+1) = q at least one
  have under : r < (q+1)*(b+c) := by
    rw [Nat.div_div_eq_div_mul] at e0
    have := Nat.lt_mul_div_succ r (Nat.mul_pos pos (Nat.succ_pos (b/c)))
    rw [e0] at this
    refine Nat.lt_of_lt_of_le this ?_
    rw [Nat.mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.mul_div_le b c
    rw [Nat.mul_succ]; omega
  have less : q*b ≤ guess b r c*b := Nat.mul_le_mul_right _ least
  have a : r-guess b r c*b < b + (q+1)*c := by
    have : (q+1)*(b+c) = q*b + b + (q+1)*c := by rw [Nat.mul_add,Nat.succ_mul]
    omega
  have b1 : 2^254*((q+1)*c) ≤ (r/b+1)*b := by
    calc 2^254*((q+1)*c) = (q+1)*(2^254*c) := by rw [Nat.mul_left_comm]
      _ ≤ (r/b+1)*b := Nat.mul_le_mul (Nat.succ_le_succ one) top
  have := (Nat.mul_lt_mul_left (by decide : 0 < 2^254)).mpr a
  rw [Nat.mul_add] at this
  exact Nat.lt_of_lt_of_le this (Nat.add_le_add_left b1 _)

theorem round (pos : 0 < c) (top : 2^254*c ≤ b) (more : b ≤ r) :
    left b (r-guess b r c*b) < left b r := by
  have big : 0 < b := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) pos) top
  have near := guess_near pos top more
  have some_ : r/b ≠ 0 := by have := Nat.div_pos more big; omega
  by_cases one : r/b = 1
  · have : r-guess b r c*b < b := by
      have := Nat.mul_le_mul_right b (Nat.le_max_left 1 (r/c/(b/c+1)))
      change 1*b ≤ guess b r c*b at this
      have := Nat.lt_mul_div_succ r big
      rw [one] at this
      omega
    unfold left
    rw [ite_eq_left (Nat.div_eq_of_lt this),ite_eq_right some_,ite_eq_left one]
    decide
  -- the new quotient is at most `1 + x/2^254`
  have near' : 2^254*((r-guess b r c*b)/b) < 2^254 + (r/b+1) := by
    refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
    rw [Nat.mul_assoc,Nat.add_mul]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) near
  unfold left
  generalize (r-guess b r c*b)/b = y at near' ⊢
  generalize r/b = x at near' some_ one ⊢
  rw [ite_eq_right some_,ite_eq_right one]
  by_cases few : y ≤ 1
  · split <;> (try split) <;> omega
  have least : 2^253*y ≤ x := by omega
  have grown : y.log2+253 ≤ x.log2 := by
    refine (Nat.le_log2 some_).mpr (Nat.le_trans ?_ least)
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  omega

theorem start (a b : Nat) : Inv a b 0 a := by unfold Inv; omega

theorem start' {a q : Nat} (none_ : q = 0) (all : r = a) : Inv a b q r := by subst none_ all; exact start ..

theorem exit {a q : Nat} (h : Inv a b q r) (last : r < b) : q = a/b ∧ r = a%b := by
  subst h
  have pos : 0 < b := by omega
  rw [Nat.mul_comm q,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt last,Nat.mod_eq_of_lt last]
  exact ⟨rfl,rfl⟩

theorem round' {a q q' r' e : Nat} (h : Inv a b q r) (more : b ≤ r) (pos : 0 < c) (top : 2^254*c ≤ b)
    (he : e = guess b r c) (hr : r' = r-e*b) (hq : q' = q+e) : Inv a b q' r' ∧ left b r' < left b r := by
  subst he hr hq
  refine ⟨?_,round pos top more⟩
  have := guess_fits pos more
  unfold Inv at h ⊢
  rw [Nat.add_mul]; omega

section
/-! A round in the code. It shifts both numbers by the bit length of the divisor's high word `x`, so `P` is the
power of two above `x`. The halves of the shifted numbers give the estimate `e`. -/
variable {a q q' r' P x s e : Nat} (L : Shift.Length x s P) (high : x*EVM.modulus ≤ b) (more : b ≤ r)
  (he : e = EVM.flag (r/P/2/(b/P/2+1) = 0) + r/P/2/(b/P/2+1))
include L more he

omit L more in
theorem estimate : e = guess b r (P*2) := by
  rw [he,Nat.div_div_eq_div_mul b,Nat.div_div_eq_div_mul r]
  unfold guess EVM.flag
  generalize r/(P*2)/(b/(P*2)+1) = n
  by_cases z : n = 0
  · subst z; rfl
  · rw [ite_eq_right z,Nat.zero_add]; exact (Nat.max_eq_right (by omega)).symm

theorem estimate_fits : e*b ≤ r := by
  have := L.two
  rw [estimate he]; exact guess_fits (by omega) more

theorem estimate_total (h : Inv a b q r) : (q+e)*b ≤ a := by
  have := estimate_fits L more he
  unfold Inv at h
  rw [Nat.add_mul]; omega

theorem estimate_share (some : 0 < b) (h : Inv a b q r) : q+e ≤ a/b :=
  (Nat.le_div_iff_mul_le some).mpr (estimate_total L more he h)

include high in
theorem round_words (h : Inv a b q r) (hr : r' = r-e*b) (hq : q' = q+e) : Inv a b q' r' ∧ left b r' < left b r := by
  have := L.two
  refine round' h more (by omega) (Nat.le_trans ?_ high) (estimate he) hr hq
  rw [show EVM.modulus = 2^255*2 from rfl]
  calc 2^254*(P*2) = 2^255*P := by rw [Nat.mul_comm P,← Nat.mul_assoc]
    _ ≤ 2^255*(2*x) := Nat.mul_le_mul_left _ L.near
    _ = x*(2^255*2) := by rw [Nat.mul_comm x,Nat.mul_assoc]
end

end Hence.Core.Math.Division
