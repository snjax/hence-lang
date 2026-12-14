import rounding.Surplus

/-! Certifying exact settlement for one Curve quote. All comparisons work
over the reals. With rational data the final predicate is rational arithmetic. -/
namespace Rounding.Stable

/-- C^4 times the original polynomial at B/C. -/
def scaled (u v b c : ℝ) := u*c^4 - v*b*c^3 - b^4

theorem scaledEq {u v b c : ℝ} (hc : c ≠ 0) :
    poly u v (b/c) * c^4 = scaled u v b c := by
  calc
    _ = u*c^4 - v*(b/c*c)*c^3 - (b/c*c)^4 := by unfold poly; ring
    _ = _ := by rw [div_mul_cancel₀ b hc]; rfl

/-- Sign of B - C*D without computing the root D. -/
def cut (u v b c : ℝ) : Prop :=
  if 0 < c then 0 < b ∧ scaled u v b c ≤ 0
  else if c < 0 then 0 ≤ b ∨ 0 ≤ scaled u v b c
  else 0 ≤ b

theorem cutCorrect {u v b c d : ℝ} (hv : 0 ≤ v) (hd : 0 < d)
    (rootEq : poly u v d = 0) : cut u v b c ↔ 0 ≤ b - c*d := by
  have sign (t : ℝ) (ht : 0 ≤ t) :
      (poly u v t ≤ 0 ↔ d ≤ t) ∧ (0 ≤ poly u v t ↔ t ≤ d) := by
    rcases lt_trichotomy t d with h|h|h
    · have p := falling (u := u) hv ht h
      rw [rootEq] at p
      simp [p.le, p.not_ge, h.le, h.not_ge]
    · simp [h, rootEq]
    · have p := falling (u := u) hv hd.le h
      rw [rootEq] at p
      simp [p.le, p.not_ge, h.le, h.not_ge]
  unfold cut
  rcases lt_trichotomy c 0 with neg|eq|pos
  · rw [ite_eq_right neg.not_gt, ite_eq_left neg]
    by_cases hb : 0 ≤ b
    · exact iff_of_true (Or.inl hb) (sub_nonneg.mpr ((mul_neg_of_neg_of_pos neg hd).le.trans hb))
    have hc : 0 < c^4 := by have := neg.ne; positivity
    rw [or_iff_right hb, ← scaledEq neg.ne, mul_nonneg_iff_of_pos_right hc,
      (sign _ (div_nonneg_of_nonpos (not_le.mp hb).le neg.le)).2,
      div_le_iff_of_neg neg, sub_nonneg, mul_comm d]
  · simp [eq]
  · rw [ite_eq_left pos]
    by_cases hb : 0 < b
    · rw [and_iff_right hb, ← scaledEq pos.ne', ← zero_mul (c^4), mul_le_mul_iff_left₀ (pow_pos pos 4),
        (sign _ (div_nonneg hb.le pos.le)).1, le_div_iff₀ pos, zero_mul, sub_nonneg, mul_comm d]
    · have h : b < c*d := lt_of_le_of_lt (not_lt.mp hb) (mul_pos pos hd)
      simp [hb, sub_nonneg, h.not_ge]

-- Two surfaces at the same D. The fourth powers cancel.
def allowed (a x y z h k t : ℝ) : Prop :=
  let r := y - t/k
  let u := U a x y z
  let v := V a x y z
  0 ≤ r ∧ cut u v (U a (x+h) r z - u) (V a (x+h) r z - v)

theorem allowedIff {a x y z h k g : ℝ} (ha : 1 ≤ a) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hh : 0 < h) (hk : 0 < k)
    (trade : Gross a x y z h g) (t : ℝ) : allowed a x y z h k t ↔ t ≤ k*g := by
  obtain ⟨_,lt,d,hd,pre,post⟩ := trade
  rw [identity] at pre
  have hv : 0 ≤ V a x y z := by unfold V; have := sub_nonneg.mpr ha; positivity
  have cmp : t ≤ k*g ↔ y-g ≤ y-t/k := by
    rw [mul_comm k, ← div_le_iff₀ hk]
    constructor <;> intro <;> linarith
  unfold allowed
  dsimp only
  rw [cmp, cutCorrect hv hd pre]
  have diff : U a (x+h) (y-t/k) z - U a x y z -
      (V a (x+h) (y-t/k) z - V a x y z)*d = Curve.residual a (x+h) z d (y-t/k) := by
    rw [identity]
    unfold poly at pre ⊢
    linarith only [pre]
  rw [diff]
  have check := test (t := y-t/k) (by linarith : 0 < a) (by positivity : 0 < x+h) hz hd (sub_pos.mpr lt) post
  exact ⟨fun p => (check p.1).mp p.2, fun le =>
    have ok := (sub_pos.mpr lt).le.trans le
    ⟨ok, (check ok).mpr le⟩⟩

theorem exactPayout {a x y z h k g : ℝ} (ha : 1 ≤ a) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hh : 0 < h) (hk : 0 < k)
    (trade : Gross a x y z h g) (n : ℕ) :
    (allowed a x y z h k n ∧ ¬ allowed a x y z h k (n+1)) ↔ ⌊k*g⌋₊ = n := by
  rw [allowedIff ha hx hy hz hh hk trade, allowedIff ha hx hy hz hh hk trade,
    not_le, Nat.floor_eq_iff (mul_pos hk trade.1).le]

/-- Fast path for an outward enclosure. It is allowed to answer "unknown". -/
noncomputable def fast (b c lo hi : ℝ) : Option Bool :=
  if 0 ≤ b-c*lo ∧ 0 ≤ b-c*hi then some true
  else if b-c*lo < 0 ∧ b-c*hi < 0 then some false
  else none

theorem adaptive {u v d lo hi : ℝ} (hv : 0 ≤ v) (hd : 0 < d)
    (rootEq : poly u v d = 0) (left : lo ≤ d) (right : d ≤ hi) (b c : ℝ) :
    (match fast b c lo hi with
     | some flag => flag = true
     | none => cut u v b c) ↔ 0 ≤ b-c*d := by
  unfold fast
  by_cases pos : 0 ≤ b-c*lo ∧ 0 ≤ b-c*hi
  · rw [ite_eq_left pos]
    apply iff_of_true rfl
    rcases le_total 0 c with h|h
    · linarith only [pos.2, mul_le_mul_of_nonneg_left right h]
    · linarith only [pos.1, mul_le_mul_of_nonpos_left left h]
  rw [ite_eq_right pos]
  by_cases neg : b-c*lo < 0 ∧ b-c*hi < 0
  · rw [ite_eq_left neg]
    have no : b-c*d < 0 := by
      rcases le_total 0 c with h|h
      · linarith only [neg.1, mul_le_mul_of_nonneg_left left h]
      · linarith only [neg.2, mul_le_mul_of_nonpos_left right h]
    exact iff_of_false (by change ¬ false = true; decide) no.not_ge
  · rw [ite_eq_right neg]
    exact cutCorrect hv hd rootEq
end Rounding.Stable
