import Stable
import UniProofs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace Curve
theorem fee_le (v f : Nat) (hf : f ≤ feeBase) : f * v / feeBase ≤ v := by
  have p := Nat.div_mul_le_self (f*v) feeBase
  exact Nat.le_of_mul_le_mul_right (le_trans p (by nlinarith)) (by decide : 0 < feeBase)

theorem exchange_correct (g f u s : Nat) (hu : 0 < u) (hf : f ≤ feeBase) :
    exchange g f u (paid g f u) s s :=
  ⟨rfl, hf, floor_correct _ _ hu⟩

theorem quote_correct (g f u : Nat) (hu : 0 < u) (hf : f ≤ feeBase) :
    get_dy g f u (quote g f u) :=
  ⟨hf, hu, Nat.sub_add_cancel (fee_le (g/u) f hf)⟩

-- All unsigned quantities, any output unit, arbitrary valid fee.
theorem gap (g f u : Nat) (hu : 0 < u) (hf : f ≤ feeBase) :
    paid g f u ≤ quote g f u ∧ quote g f u ≤ paid g f u + 1 := by
  let q := g/u
  let a := f*q/feeBase
  let b := f*g/feeBase
  let p := paid g f u
  let z := quote g f u
  have fg : 0 < feeBase := by decide
  have qlo : q * u ≤ g := Nat.div_mul_le_self .. 
  have qhi : g < (q + 1)*u := (floor_correct g u hu).2.2
  have alo : a * feeBase ≤ f*q := Nat.div_mul_le_self ..
  have ahi : f*q < (a+1)*feeBase := (floor_correct (f*q) feeBase fg).2.2
  have blo : b * feeBase ≤ f*g := Nat.div_mul_le_self ..
  have bz : b ≤ g := fee_le g f hf
  have ez : z + a = q := Nat.sub_add_cancel (fee_le q f hf)
  have lo : a*u ≤ b := by
    apply (Nat.le_div_iff_mul_le fg).mpr
    nlinarith [Nat.mul_le_mul_right u alo, Nat.mul_le_mul_left f qlo]
  have hi : b + q*u ≤ (a+1)*u + g := by
    apply Nat.le_of_mul_le_mul_right _ fg
    have r := Nat.mul_le_mul_right (g-q*u) hf
    have e := Nat.sub_add_cancel qlo
    nlinarith [Nat.mul_le_mul_right u (Nat.le_of_lt ahi),
      congrArg (f * ·) e, congrArg (feeBase * ·) e]
  have plo : p*u ≤ g-b := Nat.div_mul_le_self ..
  have phi : g-b < (p+1)*u := (floor_correct (g-b) u hu).2.2
  have hgb := Nat.sub_add_cancel bz
  have ezm := congrArg (· * u) ez
  change p ≤ z ∧ z ≤ p + 1
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_right u (show z+1 ≤ p by omega)
    nlinarith
  · by_contra! h
    have := Nat.mul_le_mul_right u (show p+2 ≤ z by omega)
    nlinarith

-- Real witness, sign change, one common D. The interval is in units of
-- normalized reserve BEFORE the conservative deduction and fee.
def residual (a x z d y : ℝ) :=
  (a*(x+y+z) + d)*(27*x*y*z) - (a*d*(27*x*y*z) + d^4)

theorem witness (a x z d lo hi : ℝ) (h : lo ≤ hi)
    (hl : residual a x z d lo ≤ 0) (hr : 0 ≤ residual a x z d hi) :
    ∃ y, lo ≤ y ∧ y ≤ hi ∧ residual a x z d y = 0 := by
  have c : Continuous (residual a x z d) := by unfold residual; fun_prop
  obtain ⟨y, ⟨lower, upper⟩, hy⟩ :=
    intermediate_value_Icc h c.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl, hr⟩)
  exact ⟨y, lower, upper, hy⟩

namespace Sample
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem pool_balanced : surface ann reserve reserve reserve d ∧ d = 3*reserve := by
  unfold surface
  decide +kernel

theorem calculated : y = 999000000499750374437968 ∧ viewAmount = 999599501 ∧
    swapAmount = 999599500 := by decide +kernel

theorem surface_error :
    ∃ r : ℝ, (y : ℝ) ≤ r ∧ r ≤ (y : ℝ)+1 ∧ residual ann x reserve d r = 0 := by
  apply witness
  · linarith
  · rw [calculated.1, pool_balanced.2]
    norm_num [residual, x, ann, amp, reserve, dx]
  · rw [calculated.1, pool_balanced.2]
    norm_num [residual, x, ann, amp, reserve, dx]
end Sample

#print axioms exchange_correct
#print axioms quote_correct
#print axioms gap
#print axioms witness
#print axioms Sample.pool_balanced
#print axioms Sample.calculated
#print axioms Sample.surface_error
end Curve
