import full.Program

namespace Proof.Curve
open Curve3Pool
set_option maxHeartbeats 4000000

-- Acceptance is guaranteed on an inner interval. The outer interval is the
-- user-facing specification. The gap accounts for cheap integer endpoints.
def inner (a x y z d : Nat) :=
  ∃ r : ℝ, 0 ≤ r ∧ Curve.residual a x z d r = 0 ∧
    |(y:ℝ) - r| ≤ 3 + r / (2*10^18)

theorem between {r : ℝ} {y : Nat} (hr : 0 ≤ r)
    (ok : |(y:ℝ) - r| ≤ 3 + r / (2*10^18)) :
    ((y-radius y : Nat):ℝ) ≤ r ∧ r ≤ ((y+radius y : Nat):ℝ) := by
  have h : y + 3*2^60 < radius y * 2^60 := by unfold radius; omega
  have h' : (y:ℝ) + 3*2^60 < (radius y:ℝ) * 2^60 := by exact_mod_cast h
  have four : (4:ℝ) ≤ radius y := by
    exact_mod_cast (show 4 ≤ radius y by unfold radius; omega)
  rw [abs_le] at ok
  rw [Nat.cast_add]
  constructor
  · by_cases le : radius y ≤ y
    · rw [Nat.cast_sub le]
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
      exact hr
  · linarith

theorem acceptsInner {a x y z d : Nat} (hd : 0 < d) (h : inner a x y z d) :
    check a x y z d := by
  obtain ⟨r,hr,root,err⟩ := h
  obtain ⟨lo,hi⟩ := between hr err
  have l := (signs hd hr root _ (Nat.cast_nonneg _)).1.mpr lo
  have u := (signs hd hr root _ (Nat.cast_nonneg _)).2.mpr hi
  unfold Curve.residual at l u
  have neg := sub_nonpos.mp l
  have pos := sub_nonneg.mp u
  apply decide_eq_true
  constructor
  · apply (signTest a x _ z d hd).1.mpr
    unfold left right
    exact_mod_cast neg
  · apply (signTest a x _ z d hd).2.mpr
    unfold left right
    exact_mod_cast pos

theorem noFalseReject {u : Guard.Input} (b : Guard.bounded u)
    (p : inner u.a u.x u.y u.z u.d) (q : inner u.a u.w u.v u.z u.d) : Guard.valid u := by
  have hd := (of_decide_eq_true b).2.2.2.2.2.2.2
  simp only [Guard.valid,b,acceptsInner hd p,acceptsInner hd q,Bool.and_self]
end Proof.Curve
