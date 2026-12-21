import Hence.EVM.Wide
import Hence.DSL.Examples.StableMath

namespace Hence.Stable
open DSL.Examples.StableMath

variable {x y z u d : Nat}

/-- A global conservative bound for all permutations of the three assets. -/
def reserveMax : Nat := 10^36
def dMax : Nat := 6*10^36
def cap : Nat := 2^241

theorem root_bound (hx : x ≤ reserveMax) (hy : y ≤ reserveMax) (hz : z ≤ reserveMax)
    (solved : solveD x y z = some d) : d ≤ dMax := by
  have le := (solveD_iff.mp solved).le (d_mono _ _ _) (d_high ..)
  simp only [reserveMax,dMax,Nat.reducePow] at *
  omega

theorem fits (hd : d ≤ dMax) : fourth d < EVM.modulus * EVM.modulus :=
  Nat.lt_of_le_of_lt (fourth_mono hd) (by decide)

/-- The first positive trial already satisfies the Y inequality for every
    sufficiently large input. The token call still receives the full amount. -/
theorem large_input (hu : cap ≤ u) (hz : 0 < z) (hd : 0 < d) (bound : d ≤ dMax) :
    solveY u z d = some 1 := by
  have positive : 0 < u := Nat.lt_of_lt_of_le (by decide : 0 < cap) hu
  have w : 27*cap ≤ weight u 1 z := by
    simp only [weight,Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (Nat.le_mul_of_pos_right _ hz)
  have rate : stableSlope*d + stableHalfRate*cap ≤ stableRate*(u+1+z) := by
    simp only [dMax,cap,Nat.reducePow,Nat.reduceMul] at *
    omega
  have limit : fourth d ≤ stableHalfRate*cap*weight u 1 z :=
    Nat.le_trans (fourth_mono bound)
      (Nat.le_trans (by decide : fourth dMax ≤ stableHalfRate*cap*(27*cap)) (Nat.mul_le_mul_left _ w))
  refine (solveY_iff positive hz hd).mpr ⟨?_,.inr ?_⟩
  · simp only [upperY,rhs,lhs,Option.some.injEq]
    apply ite_eq_left
    have scaled := Nat.mul_le_mul_right (weight u 1 z) rate
    rw [Nat.add_mul] at scaled
    exact Nat.le_trans (Nat.add_le_add_left limit _) scaled
  · have nonzero := Nat.ne_of_gt hd
    simp [upperY,rhs,lhs,weight,fourth,Nat.mul_eq_zero,nonzero]

/-- Compare the raw input before scaling, so an overflowing product never
    enters the EVM expression used by the quote engine. -/
theorem scaled_cutoff (amount : Nat) :
    (cap+10^12-1)/10^12 ≤ amount ↔ cap ≤ amount*10^12 := by
  simp only [cap,Nat.reducePow]
  omega

theorem scaled_safe (dx : Nat) (small : dx < cap)
    (hx : x ≤ reserveMax) (hy : y ≤ reserveMax) (hz : z ≤ reserveMax) :
    x + dx < EVM.modulus ∧ stableRate*(x+dx+y+z) < EVM.modulus := by
  simp only [cap,EVM.modulus,reserveMax,Nat.reducePow] at *
  omega

end Hence.Stable
