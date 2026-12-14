import amm.Criterion
import amm.Validated

namespace Curve3Pool.Order
open AMM.Newton
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def admitted (o : Order) (ε : Tolerance) : Bool :=
  decide (o.i ≠ o.j ∧ o.y + 1 ≤ o.initial) &&
  testSurface o.ann (normalized o.pool o.first) o.initial (normalized o.pool o.last) o.d ε &&
  testSurface o.ann o.x o.y o.z o.d ε

theorem exactTest (o : Order) (ε : Tolerance) (hd : 0 < o.d) (ppm : ε.ppm < 1000000)
    (f a : Nat) (hf : f ≤ Curve.feeBase) (ha : a ≤ Curve.feeBase) :
    o.admitted ε = true ↔ o.correct ε f a := by
  simp only [admitted,Bool.and_eq_true,decide_eq_true_eq,criterion hd ppm]
  constructor
  · rintro ⟨⟨⟨hne,le⟩,before⟩,after⟩
    exact o.ofTrade hne ⟨before,after,le⟩ hf ha
  · intro h
    exact ⟨⟨⟨h.1,h.2.1.2.2⟩,h.2.1.1⟩,h.2.1.2.1⟩

theorem classify (e : AMM.Frame) (o : Order) (ε : Tolerance) (hd : 0 < o.d)
    (ppm : ε.ppm < 1000000) (fit : AMM.Newton.check o)
    (f a : Nat) (hf : f ≤ Curve.feeBase) (ha : a ≤ Curve.feeBase) :
    (∃ t, loop layoutD e 255 (initialD o) = .ok t [o.d] []) ∧
    (∃ t, loop layoutY e 255 (memY o.ann o.x o.z o.d o.d) = .ok t [o.y] []) ∧
    (if o.admitted ε then o.correct ε f a else ¬ o.correct ε f a) := by
  obtain ⟨d,y⟩ := (Bool.and_eq_true ..).mp fit
  refine ⟨successD e _ _ _ _ d,successY e _ _ _ _ y,?_⟩
  rw [← exactTest o ε hd ppm f a hf ha]
  split <;> assumption
#print axioms classify
end Curve3Pool.Order
