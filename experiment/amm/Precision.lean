import amm.Acceptance

-- The stopping test is about successive integer iterates. It alone cannot
-- certify a real surface with just one unit of absolute error.
namespace Curve3Pool.Precision
open AMM.Newton
open Curve3Pool.Field
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def exampleOrder : Order :=
  let p : Pool := fun
    | .reserve i => 10^24 / unit i
    | .shares => 3 * 10^24
  ⟨p,1,0,9190 * 10^6,6000⟩
abbrev answer := 990810042210314007019906

theorem calculation :
    exampleOrder.x = 1009190000000000000000000 ∧ exampleOrder.z = 10^24 ∧
    exampleOrder.d = 3*10^24 ∧ exampleOrder.y = answer ∧ exampleOrder.ann = 6000 ∧
    nextY exampleOrder.ann exampleOrder.x exampleOrder.z exampleOrder.d answer = answer ∧
    check exampleOrder = true ∧ exampleOrder.certificate ⟨2,0⟩ 0 2 = true := by decide +kernel

theorem decisions :
    exampleOrder.admitted ⟨1,0⟩ = false ∧ exampleOrder.admitted ⟨2,0⟩ = true ∧
      exampleOrder.admitted ⟨0,1⟩ = true := by decide +kernel

theorem exceedsOne :
    ¬ surface exampleOrder.ann exampleOrder.x exampleOrder.y exampleOrder.z exampleOrder.d ⟨1,0⟩ := by
  obtain ⟨hx,hz,hd,hy,ha,_⟩ := calculation
  rw [hx,hy,hz,hd,ha]
  rintro ⟨r,_,eq,tol⟩
  norm_num [Tolerance.accepts,answer,abs_le] at tol
  obtain ⟨hl,hu⟩ := tol
  have lo : 990810042210314007019905 ≤ r := by linarith
  have hi : r ≤ 990810042210314007019907 := by linarith
  have bounds := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  norm_num [Curve.residual] at eq
  nlinarith only [bounds,lo,hi,eq]

theorem twoEnough (e : AMM.Frame) (f a : Nat) (hf : f ≤ Curve.feeBase) (ha : a ≤ Curve.feeBase) :
    (∃ t, loop layoutD e 255 (initialD exampleOrder) = .ok t [exampleOrder.d] []) ∧
    (∃ t, loop layoutY e 255 (memY exampleOrder.ann exampleOrder.x exampleOrder.z
      exampleOrder.d exampleOrder.d) = .ok t [answer] []) ∧
    exampleOrder.correct ⟨2,0⟩ f a ∧ ¬ exampleOrder.correct ⟨1,0⟩ f a := by
  obtain ⟨_,_,_,hy,_,_,fit,cert⟩ := calculation
  obtain ⟨d,y⟩ := (Bool.and_eq_true ..).mp fit
  refine ⟨successD e _ _ _ _ d,?_,exampleOrder.valid cert hf ha,fun h => exceedsOne h.2.1.2.1⟩
  rw [← hy]
  exact successY e _ _ _ _ y
#print axioms calculation
#print axioms exceedsOne
#print axioms twoEnough
end Curve3Pool.Precision
