import amm.Root
namespace Curve3Pool
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

-- At a positive root r, r * F(y) = (y - r) * (27*a*x*z*y*r + d^4).
-- This handles the decreasing part of the polynomial without assuming
-- global monotonicity on the positive half-line.
theorem signs {a x z d : Nat} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r)
    (h : Curve.residual a x z d r = 0) (y : ℝ) (hy : 0 ≤ y) :
    (Curve.residual a x z d y ≤ 0 ↔ y ≤ r) ∧ (0 ≤ Curve.residual a x z d y ↔ r ≤ y) := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < r := by
    rcases hr.eq_or_lt with eq|gt
    · rw [← eq] at h
      simp [Curve.residual,dp.ne'] at h
    · exact gt
  let k : ℝ := 27*a*x*z*y*r + (d:ℝ)^4
  have pos : 0 < k := by unfold k; positivity
  have eq : r * Curve.residual a x z d y = (y-r)*k := by
    calc
      _ = (y-r)*k + y * Curve.residual a x z d r := by unfold k Curve.residual; ring
      _ = _ := by rw [h,mul_zero,add_zero]
  constructor
  · rw [← mul_le_mul_iff_right₀ hp,eq,mul_zero,← zero_mul k,mul_le_mul_iff_left₀ pos,sub_nonpos]
  · rw [← mul_le_mul_iff_right₀ hp,eq,mul_zero,← zero_mul k,mul_le_mul_iff_left₀ pos,sub_nonneg]

theorem uniqueRoot {a x z d : Nat} (hd : 0 < d) {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h : Curve.residual a x z d r = 0) (g : Curve.residual a x z d u = 0) : r = u :=
  let s := signs hd hr h u hu
  le_antisymm (s.2.mp g.ge) (s.1.mp g.le)

-- Cross-multiply by the square of a positive denominator, keeping the
-- certificate over Nat. Each endpoint is a rational number n / b.
def lhs (a x z d n b : Nat) := (a*(b*x+n+b*z)+b*d)*(27*x*n*z)
def rhs (a x z d n b : Nat) := a*d*b*(27*x*n*z)+b^2*d^4

theorem scaled (a x z d n b : Nat) (hb : 0 < b) :
    Curve.residual a x z d ((n:ℝ)/b) * (b:ℝ)^2 =
      (lhs a x z d n b : ℝ) - (rhs a x z d n b : ℝ) := by
  have h : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold lhs rhs Curve.residual
  push_cast
  field_simp

def testSurface (a x y z d : Nat) (ε : Tolerance) : Bool :=
  let l := (y-ε.absolute)*1000000
  let u := (y+ε.absolute)*1000000
  let b := 1000000+ε.ppm
  let c := 1000000-ε.ppm
  decide (lhs a x z d l b ≤ rhs a x z d l b ∧ rhs a x z d u c ≤ lhs a x z d u c)

theorem criterion {a x y z d : Nat} {ε : Tolerance}
    (hd : 0 < d) (ppm : ε.ppm < 1000000) :
    testSurface a x y z d ε = true ↔ surface a x y z d ε := by
  let l := (y-ε.absolute)*1000000
  let u := (y+ε.absolute)*1000000
  let b := 1000000+ε.ppm
  let c := 1000000-ε.ppm
  let lo := (l:ℝ)/b
  let hi := (u:ℝ)/c
  have bp : 0 < b := by unfold b; omega
  have cp : 0 < c := by unfold c; omega
  have bp' : (0:ℝ) < b := by exact_mod_cast bp
  have cp' : (0:ℝ) < c := by exact_mod_cast cp
  have low : 0 ≤ lo := div_nonneg (Nat.cast_nonneg _) bp'.le
  have high : 0 ≤ hi := div_nonneg (Nat.cast_nonneg _) cp'.le
  have interval (r : ℝ) (hr : 0 ≤ r) : ε.accepts y r ↔ lo ≤ r ∧ r ≤ hi := by
    unfold Tolerance.accepts lo hi
    rw [abs_of_nonneg hr,abs_le,div_le_iff₀ bp',le_div_iff₀ cp']
    unfold b c u l
    rw [Nat.cast_sub ppm.le]
    by_cases hy : ε.absolute ≤ y
    · push_cast [Nat.cast_sub hy]
      constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
    · have le : (y:ℝ) ≤ ε.absolute := by exact_mod_cast Nat.le_of_not_le hy
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hy)]
      push_cast
      have nn : 0 ≤ (ε.ppm:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) hr
      constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  have order : lo ≤ hi := by
    have inRange : ε.accepts y y := by
      unfold Tolerance.accepts
      rw [sub_self,abs_zero]
      positivity
    have pair := (interval _ (Nat.cast_nonneg _)).mp inRange
    exact pair.1.trans pair.2
  have lsign : lhs a x z d l b ≤ rhs a x z d l b ↔ Curve.residual a x z d lo ≤ 0 := by
    rw [← mul_le_mul_iff_left₀ (pow_pos bp' 2),zero_mul,scaled _ _ _ _ _ _ bp,sub_nonpos]
    exact_mod_cast Iff.rfl
  have usign : rhs a x z d u c ≤ lhs a x z d u c ↔ 0 ≤ Curve.residual a x z d hi := by
    rw [← mul_le_mul_iff_left₀ (pow_pos cp' 2),zero_mul,scaled _ _ _ _ _ _ cp,sub_nonneg]
    exact_mod_cast Iff.rfl
  change decide (lhs a x z d l b ≤ rhs a x z d l b ∧ rhs a x z d u c ≤ lhs a x z d u c) = true ↔ _
  rw [decide_eq_true_eq,lsign,usign]
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨r,h1,h2,h3⟩ := Curve.witness _ _ _ _ _ _ order p q
    exact ⟨r,low.trans h1,h3,(interval r (low.trans h1)).mpr ⟨h1,h2⟩⟩
  · rintro ⟨r,hr,h,ok⟩
    obtain ⟨h1,h2⟩ := (interval r hr).mp ok
    exact ⟨(signs hd hr h lo low).1.mpr h1,(signs hd hr h hi high).2.mpr h2⟩
#print axioms criterion
end Curve3Pool
