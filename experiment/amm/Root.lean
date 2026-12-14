import Curve3Pool

namespace Curve3Pool
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

-- The certificate is Nat-only. Its producer can choose a different radius
-- for either point, subject to the same tolerance.
def left (a x z d y : Nat) := (a*(x+y+z)+d)*(27*x*y*z)
def right (a x z d y : Nat) := a*d*(27*x*y*z)+d^4
def bracket (a x y z d radius : Nat) (ε : Tolerance) : Bool :=
  let lo := y-radius
  let hi := y+radius
  decide (radius*1000000 ≤ ε.absolute*1000000 + ε.ppm*lo ∧
    left a x z d lo ≤ right a x z d lo ∧
    right a x z d hi ≤ left a x z d hi)

theorem root {a x y z d radius : Nat} {ε : Tolerance}
    (h : bracket a x y z d radius ε) : surface a x y z d ε := by
  unfold bracket at h
  obtain ⟨bound,hlo,hhi⟩ := of_decide_eq_true h
  unfold left right at hlo hhi
  have lo : Curve.residual a x z d (↑(y-radius : Nat)) ≤ 0 := by
    unfold Curve.residual
    apply sub_nonpos.mpr
    exact_mod_cast hlo
  have hi : 0 ≤ Curve.residual a x z d (↑(y+radius : Nat)) := by
    unfold Curve.residual
    apply sub_nonneg.mpr
    exact_mod_cast hhi
  have le : ((y-radius : Nat) : ℝ) ≤ ((y+radius : Nat) : ℝ) := by
    exact_mod_cast (show y-radius ≤ y+radius by omega)
  obtain ⟨r,l,u,eq⟩ := Curve.witness _ _ _ _ _ _ le lo hi
  have nonneg := le_trans (Nat.cast_nonneg _) l
  refine ⟨r,nonneg,eq,?_⟩
  have hb : (radius:ℝ)*1000000 ≤ (ε.absolute:ℝ)*1000000 + ε.ppm*((y-radius : Nat):ℝ) := by
    exact_mod_cast bound
  have scale := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) ε.ppm)
  have diff : (y:ℝ) ≤ ((y-radius:Nat):ℝ) + radius := by
    exact_mod_cast (show y ≤ y-radius+radius by omega)
  rw [Nat.cast_add] at u
  unfold Tolerance.accepts
  rw [abs_of_nonneg nonneg,abs_le]
  constructor <;> linarith

-- A fixed point is not required. At the historical iteration cap the last
-- iterate is returned. This relation also records exactly when early exit occurs.
inductive Trace (f : Nat → Nat) : Nat → Nat → Nat → Prop
  | cap (x) : Trace f 0 x x
  | stop (n x) (h : f x ≤ x+1 ∧ x ≤ f x+1) : Trace f (n+1) x (f x)
  | next (n x r) (h : ¬(f x ≤ x+1 ∧ x ≤ f x+1)) (tail : Trace f n (f x) r) :
    Trace f (n+1) x r

theorem trace (f : Nat → Nat) (n x r : Nat) :
    Trace f n x r ↔ Curve.iterate f n x = r := by
  induction n generalizing x with
  | zero =>
    constructor
    · rintro ⟨⟩
      rfl
    · rintro rfl
      exact .cap _
  | succ n ih =>
    rw [Curve.iterate]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      cases h with
      | stop _ _ h => simp [h]
      | next _ _ _ h t => simp [h,(ih _).mp t]
    · split
      · intro eq
        rw [← eq]
        exact .stop _ _ (by assumption)
      · intro eq
        exact .next _ _ _ (by assumption) ((ih _).mpr eq)

theorem uniqueTrace (f : Nat → Nat) (x : Nat) : ∃! r, Trace f 255 x r :=
  ⟨Curve.iterate f 255 x,(trace ..).mpr rfl,fun _ h => ((trace ..).mp h).symm⟩

#print axioms root
#print axioms uniqueTrace
end Curve3Pool
