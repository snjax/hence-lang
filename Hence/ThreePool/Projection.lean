import Hence.IR.Auto.ProjectionWidths
import Hence.ThreePool.Bindings

/-! Shared storage assumptions for public reads and state-changing methods. -/
namespace Hence.ThreePool
open EVM IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

theorem projection : Surface.Projection fields storage := by verify_projection fields

/-- Address bounds used by the base interface. The token bound is also needed for external calls. -/
def readWidths (a : Pool) :=
  a.coins.x < 2^160 ∧ a.coins.y < 2^160 ∧ a.coins.z < 2^160 ∧
  a.owner < 2^160 ∧ a.futureOwner < 2^160

variable {a : Pool} {s : Storage.State}

theorem bitFits (b : Bool) : (if b then 1 else 0) < 2 := by cases b <;> decide

/-- Additional getters can expose an address used only in calls in the
    base interface. Check the inferred projection against all available
    bounds, including the token address and the boolean encoding. -/
theorem narrow (small : readWidths a) (_token : a.token < 2^160) :
    Surface.Narrow fields a := by
  simp [readWidths] at small
  simp at _token
  verify_narrow fields with [Math.Triple.get, small, _token, bitFits]

theorem addressable (a : Pool) : (storage a).length ≤ modulus := by
  rw [slotCount]
  decide

structure Ready (a : Pool) (s : Storage.State) : Prop where
  fits : Fits storage a s
  valid : s.Valid
  narrow : readWidths a
  token : a.token < 2^160

theorem Ready.getters (h : Ready a s) : Surface.Represents fields a s :=
  (projection.represents_iff h.fits h.valid (addressable a)).mpr (ThreePool.narrow h.narrow h.token)

theorem Ready.words (h : Ready a s) : Words storage a :=
  h.fits.words h.valid (addressable a)

/-- Additional unfolding rules can be supplied for nontrivial accessors. -/
macro "pool_widths " h:ident " [" rules:ident,* "]" : tactic =>
  `(tactic| (
    try (refine ⟨Ready.fits $h, ?_⟩)
    derive_widths (Ready.words $h), (And.intro (Ready.narrow $h) (Ready.token $h))
      using storage [readWidths, Math.Triple.Fits, $[$rules:ident],*]))

/-- Project a method's width predicate or the same predicate paired with
Fits. Conjunctive predicates are traversed without naming the method. -/
macro "pool_widths " h:ident : tactic => `(tactic| pool_widths $h [])

end Hence.ThreePool
