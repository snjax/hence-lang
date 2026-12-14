import CurveProofs

/-! Exact three-coin surface shared with the original experiment.
    x receives the input, y pays the output, z stays fixed. -/
namespace Rounding.Stable
open Curve

def U (a x y z : ℝ) := 27 * x * y * z * (a * (x + y + z))
def V (a x y z : ℝ) := 27 * x * y * z * (a - 1)
def poly (u v d : ℝ) := u - v * d - d^4

theorem identity (a x y z d : ℝ) :
    Curve.residual a x z d y = poly (U a x y z) (V a x y z) d := by
  unfold Curve.residual poly U V
  ring

theorem falling {u v p q : ℝ} (hv : 0 ≤ v) (hp : 0 ≤ p) (lt : p < q) :
    poly u v q < poly u v p := by
  have h : p^4 < q^4 := pow_lt_pow_left₀ lt hp (by decide)
  unfold poly
  linarith only [h, mul_le_mul_of_nonneg_left lt.le hv]

theorem root {a x y z : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ d : ℝ, 0 < d ∧ Curve.residual a x z d y = 0 := by
  let u := U a x y z
  let v := V a x y z
  have hu : 0 < u := by unfold u U; positivity
  have hv : 0 ≤ v := by have := sub_nonneg.mpr ha; unfold v V; positivity
  have endpt : 0 ≤ u+1 := by positivity
  have h4 : u+1 ≤ (u+1)^4 := by
    have h : 1 ≤ (u+1)^3 := one_le_pow₀ (by linarith)
    rw [show 4 = 3+1 from rfl, pow_succ]
    simpa using mul_le_mul_of_nonneg_right h endpt
  have lo : 0 < poly u v 0 := by simpa [poly]
  have hi : poly u v (u+1) ≤ 0 := by
    unfold poly
    linarith only [h4, mul_nonneg hv endpt]
  have c : Continuous (poly u v) := by unfold poly; fun_prop
  obtain ⟨d, ⟨hd,_⟩, eq⟩ :=
    intermediate_value_Icc' endpt c.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hi,lo.le⟩)
  refine ⟨d, lt_of_le_of_ne hd ?_, (identity a x y z d).trans eq⟩
  intro e
  exact lo.ne (e ▸ eq.symm : 0 = poly u v 0)

-- At a positive root r, the sign of the Curve.residual at t decides t ≥ r.
theorem test {a x z d r t : ℝ} (ha : 0 < a) (hx : 0 < x) (hz : 0 < z)
    (hd : 0 < d) (hr : 0 < r) (eq : Curve.residual a x z d r = 0) (ht : 0 ≤ t) :
    0 ≤ Curve.residual a x z d t ↔ r ≤ t := by
  have h : Curve.residual a x z d t * r =
      (t-r) * (27*a*x*z*t*r + d^4) := by
    rw [← sub_zero (Curve.residual a x z d t * r), ← zero_mul t, ← eq]
    unfold Curve.residual
    ring
  have hp : 0 < 27*a*x*z*t*r + d^4 := by positivity
  rw [← mul_nonneg_iff_of_pos_right hr, h, mul_nonneg_iff_of_pos_right hp, sub_nonneg]

theorem unique {a x z d r t : ℝ} (ha : 0 < a) (hx : 0 < x) (hz : 0 < z)
    (hd : 0 < d) (hr : 0 < r) (eq : Curve.residual a x z d r = 0)
    (ht : 0 < t) (et : Curve.residual a x z d t = 0) : r = t :=
  le_antisymm ((test ha hx hz hd hr eq ht.le).mp et.ge)
    ((test ha hx hz hd ht et hr.le).mp eq.ge)

theorem swap (a x y z d : ℝ) : Curve.residual a x z d y = Curve.residual a y z d x := by
  unfold Curve.residual
  ring

-- Every positive exact-in trade has a unique physical output coordinate.
theorem afterInput {a x y z d h : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hd : 0 < d) (hh : 0 < h)
    (eq : Curve.residual a x z d y = 0) :
    ∃ r, 0 < r ∧ r < y ∧ Curve.residual a (x+h) z d r = 0 := by
  have above := (test ha hy hz hd hx ((swap a y x z d).trans eq)
    (by positivity : 0 ≤ x+h)).mpr (by linarith)
  rw [swap] at above
  have below : Curve.residual a (x+h) z d 0 < 0 := by
    simp only [Curve.residual, mul_zero, zero_mul, zero_add, zero_sub, neg_lt_zero]
    positivity
  obtain ⟨r,hr,hry,er⟩ := witness a (x+h) z d 0 y hy.le below.le above
  refine ⟨r, lt_of_le_of_ne hr ?_, lt_of_le_of_ne hry ?_, er⟩
  · rintro rfl
    exact below.ne er
  · rintro rfl
    rw [swap] at er eq
    have := unique ha hy hz hd hx eq (by positivity) er
    linarith
end Rounding.Stable
