import Hence.DSL.Boundary

namespace Hence.DSL.Examples.StableMath

/- Closed instances keep the coefficients visible to arithmetic tactics.
   The linker supplies the same arguments to the DSL family. -/
scoped notation "stableRate" => (6000 : Nat)
scoped notation "stableSlope" => (5999 : Nat)
scoped notation "stableHalfRate" => (3000 : Nat)
scoped notation "stableFeeDivisor" => (2500 : Nat)
scoped notation "stableAdminDivisor" => (2 : Nat)

/- Three normalized reserves. Multiplication by 27xyz clears
   the denominator of the StableSwap equation. Both sides stay in Nat. -/
def weight (x y z : Nat) := 27*x*y*z
def lhs (x y z : Nat) := stableRate*(x+y+z)*weight x y z
def fourth (d : Nat) := d*d*d*d
def rhs (w d : Nat) := stableSlope*d*w + fourth d
def Above (x y z d : Nat) : Prop := rhs (weight x y z) d ≤ lhs x y z
def upperD (x y z : Nat) : Boundary.Test :=
  fun t => some (if lhs x y z ≤ rhs (weight x y z) t then 1 else 0)
def upperY (u z d : Nat) : Boundary.Test :=
  fun t => some (if rhs (weight u t z) d ≤ lhs u t z then 1 else 0)

def solveD (x y z : Nat) := Boundary.run (upperD x y z) (2*(x+y+z))
def solveY (u z d : Nat) := Boundary.run (upperY u z d) (fourth d)

variable {x y z d k u v w : Nat}

theorem weight_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < weight x y z :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hx) hy) hz

theorem fourth_mono (h : d ≤ k) : fourth d ≤ fourth k :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h) h

theorem rhs_mono (w : Nat) (h : d ≤ k) : rhs w d ≤ rhs w k :=
  Nat.add_le_add (Nat.mul_le_mul_right w (Nat.mul_le_mul_left stableSlope h)) (fourth_mono h)

theorem rhs_strict (hw : 0 < w) (h : d < k) : rhs w d < rhs w k :=
  Nat.add_lt_add_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (by omega) hw) (fourth_mono (Nat.le_of_lt h))

theorem Above.lower (h : Above x y z d) (le : k ≤ d) : Above x y z k :=
  Nat.le_trans (rhs_mono _ le) h

theorem Above.raiseY (h : Above x y z d) (le : y ≤ v) : Above x v z d := by
  have wt : weight x y z ≤ weight x v z :=
    Nat.mul_le_mul_right z (Nat.mul_le_mul_left (27*x) le)
  have rate : stableSlope*d ≤ stableRate*(x+y+z) := by
    by_cases empty : weight x y z = 0
    · have zero : fourth d = 0 := by simpa [Above,lhs,rhs,empty] using h
      have dz : d = 0 := by simpa [fourth,Nat.mul_eq_zero] using zero
      omega
    · unfold Above rhs lhs at h
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right _ _) h)
        (Nat.pos_of_ne_zero empty)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le wt
  have view := Nat.mul_le_mul_right r rate
  have more : stableRate*(x+y+z) ≤ stableRate*(x+v+z) := by omega
  have finish := Nat.mul_le_mul_right (weight x v z) more
  unfold Above rhs lhs at h ⊢
  refine Nat.le_trans ?_ finish
  rw [hr,Nat.mul_add,Nat.mul_add]
  omega

theorem d_mono (x y z : Nat) : Boundary.Monotone (upperD x y z) := by
  intro a b le h
  simp [upperD] at h ⊢
  exact Nat.le_trans h (rhs_mono _ le)

theorem y_mono (u z d : Nat) : Boundary.Monotone (upperY u z d) := by
  intro a b le h
  simp [upperY] at h ⊢
  exact Above.raiseY h le

theorem d_total (x y z : Nat) : Boundary.Total (upperD x y z) := by
  intro n; unfold upperD; split <;> simp
theorem y_total (u z d : Nat) : Boundary.Total (upperY u z d) := by
  intro n; unfold upperY; split <;> simp

theorem d_high (x y z : Nat) :
    upperD x y z (2*(x+y+z)) = some 1 := by
  simp [upperD,rhs,lhs]
  apply ite_eq_left
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact Nat.mul_le_mul_right _ (by omega)

theorem y_high (hu : 0 < u) (hz : 0 < z) (hd : 0 < d) :
    upperY u z d (fourth d) = some 1 := by
  have d4 : d ≤ fourth d := by
    unfold fourth
    exact Nat.le_mul_of_pos_left d (Nat.mul_pos (Nat.mul_pos hd hd) hd)
  have weight_ge : fourth d ≤ weight u (fourth d) z :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hu))
      (Nat.le_mul_of_pos_right _ hz)
  simp [upperY,rhs,lhs]
  apply ite_eq_left
  apply Nat.le_trans (Nat.add_le_add_left weight_ge _)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- A D or Y certificate consists of adjacent inequalities, independent of
    any iteration count or concrete algorithm chosen by a backend. -/
theorem solveD_iff :
    solveD x y z = some d ↔ Boundary.Crosses (upperD x y z) d := by
  rw [solveD,Boundary.run_iff (d_total _ _ _) (d_mono _ _ _)]
  exact ⟨And.right,fun h => ⟨h.le (d_mono _ _ _) (d_high ..),h⟩⟩

theorem solveY_iff (hu : 0 < u) (hz : 0 < z) (hd : 0 < d) :
    solveY u z d = some v ↔ Boundary.Crosses (upperY u z d) v := by
  rw [solveY,Boundary.run_iff (y_total _ _ _) (y_mono _ _ _)]
  exact ⟨And.right,fun h => ⟨h.le (y_mono _ _ _) (y_high hu hz hd),h⟩⟩

theorem d_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (solved : solveD x y z = some d) : 0 < d := by
  have crossing := (solveD_iff.mp solved).1
  have pos : 0 < lhs x y z := Nat.mul_pos (by omega) (weight_pos hx hy hz)
  by_cases h : d = 0
  · simp [upperD,h,rhs,fourth] at crossing; omega
  · omega

theorem y_pos (hd : 0 < d) (cross : Boundary.Crosses (upperY u z d) v) : 0 < v := by
  have ok := cross.1
  by_cases h : v = 0
  · simp [upperY,h,rhs,lhs,weight,fourth,Nat.mul_eq_zero] at ok; omega
  · omega

theorem d_exists (x y z : Nat) : ∃ d, solveD x y z = some d := by
  obtain ⟨d,exec,_⟩ := Boundary.run_exists (d_total _ _ _) (d_high x y z)
  exact ⟨d,exec⟩

theorem y_exists (hu : 0 < u) (hz : 0 < z) (hd : 0 < d) : ∃ v, solveY u z d = some v := by
  obtain ⟨v,exec,_⟩ := Boundary.run_exists (y_total _ _ _) (y_high hu hz hd)
  exact ⟨v,exec⟩

end Hence.DSL.Examples.StableMath
