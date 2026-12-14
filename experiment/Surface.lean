import CurveProofs

-- One real point for all three coordinates. Absolute error is measured
-- in normalized units, relative error in parts per million of the ideal.
structure Tolerance where
  absolute : Nat
  ppm : Nat

def Tolerance.accepts (e : Tolerance) (actual ideal : ℝ) :=
  |actual - ideal| ≤ e.absolute + e.ppm * |ideal| / 1000000

namespace Curve
invariant matchesSurface (ann x y z d : Nat) (ex ey ez : Tolerance) :=
  ∃ i j k : ℝ, residual ann i k d j = 0 ∧
    ex.accepts x i ∧ ey.accepts y j ∧ ez.accepts z k

-- y is a virtual reserve before the safety unit, fees and denormalization.
action settlement (ann x y z d initialY fee unit amount shares shares' : Nat) :=
  matchesSurface ann x y z d ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ ∧
  ∃ gross, y + 1 + gross = initialY ∧ exchange gross fee unit amount shares shares'

theorem bracket_settles (ann x y z d y0 f u s : Nat) (hu : 0 < u)
    (hf : f ≤ feeBase) (hy : y+1 ≤ y0)
    (root : ∃ r : ℝ, (y : ℝ) ≤ r ∧ r ≤ (y : ℝ)+1 ∧ residual ann x z d r = 0) :
    settlement ann x y z d y0 f u (paid (y0-y-1) f u) s s := by
  obtain ⟨r, lo, hi, eq⟩ := root
  refine ⟨⟨x, r, z, eq, ?_, ?_, ?_⟩, y0-y-1, by omega, exchange_correct _ _ _ _ hu hf⟩
  · simp [Tolerance.accepts]
  · simp [Tolerance.accepts, abs_le]
    constructor <;> linarith
  · simp [Tolerance.accepts]

namespace Sample
theorem exchange_on_surface (shares : Nat) :
    settlement ann x y reserve d reserve fee scale swapAmount shares shares := by
  exact bracket_settles _ _ _ _ _ _ _ _ _ (by decide) (by decide)
    (by rw [calculated.1]; decide) surface_error
end Sample
#print axioms bracket_settles
#print axioms Sample.exchange_on_surface
end Curve
