import rounding.Geometry

namespace Rounding.Stable

/-- Gross output at the invariant through the specified starting point. -/
def Gross (a x y z h g : ℝ) : Prop :=
  0 < g ∧ g < y ∧ ∃ d : ℝ, 0 < d ∧ Curve.residual a x z d y = 0 ∧
    Curve.residual a (x+h) z d (y-g) = 0

theorem grossExists {a x y z h : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hh : 0 < h) : ∃ g, Gross a x y z h g := by
  obtain ⟨d, hd, e⟩ := root ha hx hy hz
  obtain ⟨r, hr, lt, er⟩ := afterInput (by linarith) hx hy hz hd hh e
  exact ⟨y-r, by linarith, by linarith, d, hd, e, by rw [sub_sub_cancel]; exact er⟩

theorem grossUnique {a x y z h p q : ℝ} (ha : 1 ≤ a) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hh : 0 < h)
    (hp : Gross a x y z h p) (hq : Gross a x y z h q) : p = q := by
  obtain ⟨_,lp,d,hd,ed,ep⟩ := hp
  obtain ⟨_,lq,f,hf,ef,eq⟩ := hq
  have hv : 0 ≤ V a x y z := by unfold V; have := sub_nonneg.mpr ha; positivity
  rw [identity] at ed ef
  have he : d = f := by
    rcases lt_trichotomy d f with h|h|h
    · exact False.elim ((falling hv hd.le h (u := U a x y z)).ne (ef.trans ed.symm))
    · exact h
    · exact False.elim ((falling hv hf.le h (u := U a x y z)).ne (ed.trans ef.symm))
  subst f
  have hdiff := unique (by linarith : 0 < a) (by positivity : 0 < x+h) hz hd
    (sub_pos.mpr lp) ep (sub_pos.mpr lq) eq
  linarith only [hdiff]

-- The two starting points may have different D, as real pools do.
theorem permutation {a x z h : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hz : 0 < z)
    (hh : 0 < h) : Gross a x (x+h) z h h := by
  obtain ⟨d,hd,e⟩ := root ha hx (by positivity : 0 < x+h) hz
  exact ⟨hh, by linarith, d, hd, e, by rw [add_sub_cancel_right, swap]; exact e⟩

theorem surplusStrict {a x z h δ g : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hz : 0 < z)
    (hh : 0 < h) (hδ : 0 < δ) (trade : Gross a (x+δ) (x+h) z h g) : g < h := by
  obtain ⟨_, bound, d, hd, before, post⟩ := trade
  have diff : Curve.residual a (x+δ+h) z d x * ((x+δ)*(x+h)) =
      Curve.residual a (x+δ) z d (x+h) * ((x+δ+h)*x) - h*δ*d^4 := by
    unfold Curve.residual
    ring
  rw [before, zero_mul, zero_sub] at diff
  by_contra! ge
  have le : x+h-g ≤ x := by linarith
  have nonneg := (test (by linarith) (by positivity) hz hd (sub_pos.mpr bound) post hx.le).mpr le
  have hn := mul_nonneg nonneg (by positivity : 0 ≤ (x+δ)*(x+h))
  rw [diff] at hn
  exact (neg_neg_of_pos (by positivity : 0 < h*δ*d^4)).not_ge hn

-- k is the retained fraction after fees, expressed in output atoms per
-- normalized gross unit. If k*h is integral, even the integer observations differ.
theorem worsePayout {a x z h δ k : ℝ} {m : ℕ} (ha : 1 ≤ a) (hx : 0 < x)
    (hz : 0 < z) (hh : 0 < h) (hδ : 0 < δ) (hk : 0 < k) (align : k*h = m) :
    Gross a x (x+h) z h h ∧ ⌊k*h⌋₊ = m ∧
    (∃ g, Gross a (x+δ) (x+h) z h g) ∧
    ∀ g, Gross a (x+δ) (x+h) z h g → ⌊k*g⌋₊ < m := by
  refine ⟨permutation ha hx hz hh, by rw [align]; simp,
    grossExists ha (by positivity) (by positivity) hz hh, ?_⟩
  intro g hg
  rw [Nat.floor_lt (mul_nonneg hk.le hg.1.le), ← align]
  exact mul_lt_mul_of_pos_left (surplusStrict ha hx hz hh hδ hg) hk

-- A proportional half redemption of 2n+1 atoms. A cash-based price would
-- observe n+1 atoms instead of n+1/2. The other two coins may split exactly.
theorem halfRedemption (n : ℕ) {u : ℝ} (hu : 0 < u) :
    let initial := (2*(n:ℝ)+1)*u
    let ideal := initial/2
    let paid := ⌊ideal/u⌋₊
    paid = n ∧ initial - paid*u = ideal + u/2 ∧
    0 < u/2 ∧ (u/2)/ideal = 1/(2*(n:ℝ)+1) := by
  dsimp
  have e : (2*(n:ℝ)+1)*u/2/u = (n:ℝ)+1/2 := by
    apply (div_eq_iff hu.ne').mpr
    ring
  rw [e, (Nat.floor_eq_iff (by positivity)).mpr
    (show (n:ℝ) ≤ n+1/2 ∧ (n:ℝ)+1/2 < n+1 by constructor <;> linarith)]
  refine ⟨rfl, by ring, by positivity, ?_⟩
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

-- No positive relative tolerance alone protects an aligned integer minOut.
-- u is the input atom in normalized units. The other coins divide exactly.
theorem anyTolerance {a z h k u ε : ℝ} {m : ℕ} (ha : 1 ≤ a) (hz : 0 < z)
    (hh : 0 < h) (hk : 0 < k) (align : k*h = m) (hu : 0 < u) (tol : 0 < ε) :
    ∃ n : ℕ, let initial := (2*(n:ℝ)+1)*u
             let x := initial/2
             let actual := initial - ⌊x/u⌋₊*u
             0 < actual-x ∧ actual-x ≤ ε*x ∧
             Gross a x (x+h) z h h ∧ ⌊k*h⌋₊ = m ∧
             (∃ g, Gross a actual (x+h) z h g) ∧
             ∀ g, Gross a actual (x+h) z h g → ⌊k*g⌋₊ < m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/ε)
  have bound : 1 ≤ ε*(2*(n:ℝ)+1) := by
    have ne := (div_lt_iff₀ tol).mp hn
    linarith
  obtain ⟨_, e, hp, _⟩ := halfRedemption n hu
  refine ⟨n, ?_⟩
  dsimp only
  rw [e, add_sub_cancel_left]
  refine ⟨hp, ?_, worsePayout ha (by positivity) hz hh hp hk align⟩
  linarith only [mul_le_mul_of_nonneg_right bound hu.le]
end Rounding.Stable
