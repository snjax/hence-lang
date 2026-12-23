import Hence.Core.Math.Bisect

/-! Loops that compute a power. `x` is the product so far and `l` counts what remains. -/
namespace Hence.Core.Math.Power

/-- Repeated multiplication computes `b^n`. -/
def Inv (b n x l : Nat) : Prop := x*b^l = b^n

/-- Repeated squaring computes `min (b^n) (c+1)`. No number passes `c+1`. -/
def Capped (b n c x y l : Nat) : Prop :=
  min (x*y^l) (c+1) = min (b^n) (c+1) ∧ x ≤ c+1 ∧ y ≤ c+1

variable {b n c x y l : Nat}

theorem start : Inv b n 1 n := Nat.one_mul _

/-- The next product is at most the result, so it fits wherever the result does. -/
theorem fits (h : Inv b n x l) (more : l ≠ 0) : x*b ≤ b^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero more
  unfold Inv at h
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · exact Nat.zero_le _
  · rw [← h,Nat.pow_succ,Nat.mul_comm (b^k),← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)

theorem round {x' l' : Nat} (h : Inv b n x l) (more : l ≠ 0) (hx : x' = x*b) (hl : l'+1 = l) :
    Inv b n x' l' ∧ l' < l := by
  subst hl hx
  refine ⟨?_,Nat.lt_succ_self _⟩
  unfold Inv at h ⊢
  rw [← h,Nat.pow_succ,Nat.mul_comm (b^l'),← Nat.mul_assoc]

theorem round' {x' l' : Nat} (h : Inv b n x l) (more : l ≠ 0) (hx : x' = x*b) (hl : l' = l-1) :
    Inv b n x' l' ∧ l' < l := round h more hx (by omega)

theorem exit (h : Inv b n x l) (last : l = 0) : x = b^n := by
  subst last
  unfold Inv at h
  rwa [Nat.pow_zero,Nat.mul_one] at h

theorem cut_pow (b n c : Nat) : min ((min b (c+1))^n) (c+1) = min (b^n) (c+1) := by
  by_cases le : b ≤ c+1
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right (by omega : c+1 ≤ b)]
    cases n with
    | zero => rfl
    | succ n =>
      have one {k : Nat} (h : c+1 ≤ k) : c+1 ≤ k^(n+1) := Nat.le_trans h (Nat.le_self_pow (Nat.succ_ne_zero n) k)
      have := one (Nat.le_refl (c+1))
      have := one (k := b) (by omega)
      omega

theorem capped_start (small : y = min b (c+1)) : Capped b n c 1 y n := by
  subst small
  refine ⟨?_,Nat.succ_le_succ (Nat.zero_le _),Nat.min_le_right _ _⟩
  rw [Nat.one_mul]
  exact cut_pow ..

/-- Cutting a factor at `c+1` does not change a product that is cut there. -/
theorem cut_left (a d c : Nat) : min (min a (c+1)*d) (c+1) = min (a*d) (c+1) := by
  by_cases le : a ≤ c+1
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right (by omega : c+1 ≤ a)]
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · simp
    · have := Nat.le_mul_of_pos_right (c+1) pos
      have := Nat.mul_le_mul_right d (by omega : c+1 ≤ a)
      omega

theorem cut_right (a d c : Nat) : min (a*min d (c+1)) (c+1) = min (a*d) (c+1) := by
  rw [Nat.mul_comm a,cut_left,Nat.mul_comm]

/-- One round, with the factor used if the lowest bit of the counter is set. -/
theorem capped_round {x' y' l' : Nat} (h : Capped b n c x y l) (more : l ≠ 0)
    (hx : l%2 = 1 ∧ x' = min (x*y) (c+1) ∨ l%2 = 0 ∧ x' = x)
    (hy : y' = min (y*y) (c+1)) (hl : l' = l/2) :
    Capped b n c x' y' l' ∧ clog (l'+1) < clog (l+1) := by
  subst hl hy
  obtain ⟨h,hx',_⟩ := h
  refine ⟨⟨?_,by omega,Nat.min_le_right _ _⟩,?_⟩
  · rw [← h]
    have square : min (x'*(min (y*y) (c+1))^(l/2)) (c+1) = min (x'*(y^(2*(l/2)))) (c+1) := by
      rw [← cut_right,cut_pow,cut_right,Nat.pow_mul,Nat.pow_two]
    rw [square]
    rcases hx with ⟨odd,rfl⟩ | ⟨even,rfl⟩
    · rw [cut_left,Nat.mul_assoc,← Nat.pow_succ']
      have : 2*(l/2)+1 = l := by omega
      rw [Nat.succ_eq_add_one,this]
    · have : 2*(l/2) = l := by omega
      rw [this]
  · have pos : clog (l+1) ≠ 0 := fun z => by
      have := (clog_le (w := l+1) (n := 0)).mp (by omega)
      omega
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
    have := (clog_le (w := l+1)).mp (Nat.le_refl _)
    rw [e] at this ⊢
    refine Nat.lt_succ_of_le (clog_le.mpr ?_)
    rw [Nat.pow_succ] at this
    omega

/-- The same with one premise for every path of a round. -/
theorem capped_round' {x' y' l' : Nat} (h : Capped b n c x y l) (more : l ≠ 0)
    (odd : l%2 = 1 → x*y ≤ c → x' = x*y) (odd' : l%2 = 1 → c < x*y → x' = c+1) (even : l%2 ≠ 1 → x' = x)
    (square : y*y ≤ c → y' = y*y) (square' : c < y*y → y' = c+1) (hl : l' = l/2) :
    Capped b n c x' y' l' ∧ clog (l'+1) < clog (l+1) := by
  have cut {a d : Nat} (le : a ≤ c → d = a) (gt : c < a → d = c+1) : d = min a (c+1) := by
    by_cases small : a ≤ c
    · rw [le small]; omega
    · rw [gt (by omega)]; omega
  refine capped_round h more ?_ (cut square square') hl
  by_cases bit : l%2 = 1
  · exact .inl ⟨bit,cut (odd bit) (odd' bit)⟩
  · exact .inr ⟨by omega,even bit⟩

theorem capped_start' {x : Nat} (one : x = 1) (small : b ≤ c → y = b) (large : c < b → y = c+1) {l : Nat}
    (all : l = n) : Capped b n c x y l := by
  subst one all
  refine capped_start ?_
  by_cases le : b ≤ c
  · rw [small le]; omega
  · rw [large (by omega)]; omega

theorem start' {x l : Nat} (one : x = 1) (all : l = n) : Inv b n x l := by
  subst one all; exact start

theorem capped_exit (h : Capped b n c x y l) (last : l = 0) : x = min (b^n) (c+1) := by
  subst last
  have := h.1
  have := h.2.1
  rw [Nat.pow_zero,Nat.mul_one] at *
  omega

theorem capped_le (h : Capped b n c x y l) (last : l = 0) (small : x ≤ c) : x = b^n := by
  have := capped_exit h last
  omega

theorem capped_gt (h : Capped b n c x y l) (last : l = 0) (large : x = c+1) : c < b^n := by
  have := capped_exit h last
  omega

/-- What a finished loop says, without `min`. -/
theorem capped_end (h : Capped b n c x y l) (last : l = 0) : b^n ≤ c ∧ x = b^n ∨ c < b^n ∧ x = c+1 := by
  have := capped_exit h last
  omega

theorem capped_sizes (h : Capped b n c x y l) : x ≤ c+1 ∧ y ≤ c+1 := h.2

/-- Powers of one base are ordered like their exponents. -/
theorem exponent_le {k a b e : Nat} (base : 1 < k) (h : b < a → k^a < k^e) (le : e ≤ b+1) : a ≤ b :=
  Nat.le_of_not_lt fun lt => by
    have := (Nat.pow_lt_pow_iff_right base).mp (h lt)
    omega

end Hence.Core.Math.Power
