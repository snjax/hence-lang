import rounding.Boundary

/-! Executable arithmetic when the pre-trade coordinates are integral in a
common scale and a unit of net payment costs w integral gross units. The
scale may absorb the numerator of a rational fee multiplier. -/
namespace Rounding.Integer
open Stable

def exactSign (u v b c : ℤ) : Bool :=
  if 0 < c then decide (0 < b ∧ u*c^4 - v*b*c^3 - b^4 ≤ 0)
  else if c < 0 then decide (0 ≤ b ∨ 0 ≤ u*c^4 - v*b*c^3 - b^4)
  else decide (0 ≤ b)

def quick (b c lo hi : ℤ) : Option Bool :=
  if 0 ≤ b-c*lo ∧ 0 ≤ b-c*hi then some true
  else if b-c*lo < 0 ∧ b-c*hi < 0 then some false
  else none

def bracket (u v lo hi : ℤ) : Bool :=
  decide (0 ≤ lo ∧ 0 ≤ hi ∧ 0 ≤ u-v*lo-lo^4 ∧ u-v*hi-hi^4 ≤ 0)

-- A bad hint is harmless. Only a certified answer escapes the fast path.
def sign (u v b c lo hi : ℤ) : Bool :=
  if bracket u v lo hi then
    match quick b c lo hi with
    | some result => result
    | none => exactSign u v b c
  else exactSign u v b c

theorem exactCast (u v b c : ℤ) :
    exactSign u v b c = true ↔ cut u v b c := by
  unfold exactSign cut scaled
  by_cases cp : 0 < c
  · have cr : 0 < (c : ℝ) := by exact_mod_cast cp
    rw [ite_eq_left cp, ite_eq_left cr, decide_eq_true_eq]
    norm_cast
  rw [ite_eq_right cp, ite_eq_right (by exact_mod_cast cp : ¬ 0 < (c:ℝ))]
  by_cases cn : c < 0
  · rw [ite_eq_left cn, ite_eq_left (by exact_mod_cast cn : (c:ℝ) < 0), decide_eq_true_eq]
    norm_cast
  · rw [ite_eq_right cn, ite_eq_right (by exact_mod_cast cn : ¬ (c:ℝ) < 0), decide_eq_true_eq]
    norm_cast

theorem quickCast (b c lo hi : ℤ) : quick b c lo hi = fast b c lo hi := by
  unfold quick fast
  have e (t : ℤ) : (0 ≤ (b:ℝ)-c*t) ↔ 0 ≤ b-c*t := by norm_cast
  have f (t : ℤ) : ((b:ℝ)-c*t < 0) ↔ b-c*t < 0 := by norm_cast
  simp only [e, f]

theorem signCorrect (u v b c lo hi : ℤ) {d : ℝ} (hv : 0 ≤ (v:ℝ))
    (hd : 0 < d) (eq : poly u v d = 0) :
    sign u v b c lo hi = true ↔ 0 ≤ (b:ℝ)-c*d := by
  have fallback := (exactCast u v b c).trans (cutCorrect hv hd eq)
  unfold sign
  split
  · next valid =>
    have bounds : 0 ≤ (lo:ℝ) ∧ 0 ≤ (hi:ℝ) ∧ 0 ≤ poly u v lo ∧ poly u v hi ≤ 0 := by
      rw [bracket, decide_eq_true_eq] at valid
      unfold poly
      exact_mod_cast valid
    have left : (lo:ℝ) ≤ d := by
      by_contra! gt
      have h := falling (u := u) hv hd.le gt
      rw [eq] at h
      exact h.not_ge bounds.2.2.1
    have right : d ≤ (hi:ℝ) := by
      by_contra! gt
      have h := falling (u := u) hv bounds.2.1 gt
      rw [eq] at h
      exact h.not_ge bounds.2.2.2
    rw [quickCast, ← adaptive hv hd eq left right b c]
    cases fast b c lo hi with
    | none => exact exactCast ..
    | some result => exact Iff.rfl
  · exact fallback

def threshold (a x y z h w lo hi t : ℤ) : Bool :=
  let r := y - t*w
  if r < 0 then false else
    let u := 27*x*y*z*(a*(x+y+z))
    let v := 27*x*y*z*(a-1)
    let b := 27*(x+h)*r*z*(a*(x+h+r+z)) - u
    let c := 27*(x+h)*r*z*(a-1) - v
    sign u v b c lo hi

def certify (a x y z h w lo hi : ℤ) (n : ℕ) : Bool :=
  threshold a x y z h w lo hi n && !threshold a x y z h w lo hi (n+1)

theorem thresholdCorrect {a x y z h w : ℤ} {g : ℝ} (ha : 1 ≤ (a:ℝ)) (hx : 0 < (x:ℝ))
    (hy : 0 < (y:ℝ)) (hz : 0 < (z:ℝ)) (hh : 0 < (h:ℝ)) (hw : 0 < (w:ℝ))
    (trade : Gross a x y z h g) (lo hi t : ℤ) :
    threshold a x y z h w lo hi t = true ↔ (t:ℝ) ≤ (1/(w:ℝ))*g := by
  rw [← allowedIff ha hx hy hz hh (one_div_pos.mpr hw) trade]
  unfold allowed threshold
  dsimp only
  rw [one_div, div_inv_eq_mul]
  obtain ⟨_,_,d,hd,pre,_⟩ := trade
  rw [identity] at pre
  have hv : 0 ≤ V a x y z := by have := sub_nonneg.mpr ha; unfold V; positivity
  rw [cutCorrect hv hd pre]
  by_cases hr : y-t*w < 0
  · have bad : (y:ℝ) - t*w < 0 := by exact_mod_cast hr
    simp [hr, bad.not_ge]
  rw [ite_eq_right hr, and_iff_right (by exact_mod_cast not_lt.mp hr : 0 ≤ (y:ℝ) - t*w)]
  unfold U V at pre hv ⊢
  rw [signCorrect _ _ _ _ _ _ (by push_cast; exact hv) hd (by push_cast; exact pre)]
  push_cast
  rfl

theorem certifyIff {a x y z h w : ℤ} {g : ℝ} (ha : 1 ≤ (a:ℝ)) (hx : 0 < (x:ℝ))
    (hy : 0 < (y:ℝ)) (hz : 0 < (z:ℝ)) (hh : 0 < (h:ℝ)) (hw : 0 < (w:ℝ))
    (trade : Gross a x y z h g) (lo hi : ℤ) (n : ℕ) :
    certify a x y z h w lo hi n = true ↔ ⌊1/(w:ℝ)*g⌋₊ = n := by
  rw [certify, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    thresholdCorrect ha hx hy hz hh hw trade, thresholdCorrect ha hx hy hz hh hw trade,
    not_le, Nat.floor_eq_iff (mul_pos (one_div_pos.mpr hw) trade.1).le]
  push_cast
  rfl
end Rounding.Integer

-- Exact integer boundary, fast branch, unresolved branch, and incorrect hint.
namespace Rounding.Integer
#guard quick 6 2 3 3 == some true
#guard quick 6 2 2 4 == none
#guard sign 84 1 6 2 2 4
#guard !sign 84 1 5 2 2 4
#guard !sign 84 1 5 2 0 1
#guard certify 6000 10 20 50 10 1 0 100 10
#guard !certify 6000 10 20 50 10 1 0 100 9
#guard !certify 6000 10 20 50 10 1 0 100 11
-- Rescale the original balanced sample by 2499 for a 2499/2500 multiplier.
#guard let x := 2499*10^24
       certify 6000 x x x (2499*10^21) (2500*10^12) (3*x) (3*x) 999599500
end Rounding.Integer
