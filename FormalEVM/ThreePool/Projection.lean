import FormalEVM.IR.Auto.ProjectionWidths
import FormalEVM.ThreePool.Bindings

/-! Shared storage assumptions for public reads and state-changing methods. -/
namespace FormalEVM.ThreePool
open EVM IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

theorem projection : Surface.Projection fields storage := by verify_projection fields

/-- Only the public address fields are narrower than a storage word. -/
def readWidths (a : Pool) :=
  a.coins.x < 2^160 ∧ a.coins.y < 2^160 ∧ a.coins.z < 2^160 ∧
  a.owner < 2^160 ∧ a.futureOwner < 2^160

variable {a : Pool} {s : Storage.State}

theorem narrow_iff : Surface.Narrow fields a ↔ readWidths a := by
  verify_narrow fields with [readWidths, Math.Triple.get]

theorem addressable (a : Pool) : (storage a).length ≤ modulus := by
  rw [slotCount]
  decide

theorem represents_iff (fits : Fits storage a s) (valid : s.Valid) :
    Surface.Represents fields a s ↔ readWidths a :=
  (projection.represents_iff fits valid (addressable a)).trans narrow_iff

theorem represents (fits : Fits storage a s) (valid : s.Valid) (narrow : readWidths a) :
    Surface.Represents fields a s :=
  (represents_iff fits valid).mpr narrow

/-- The LP token address is private. Only actions that use it need this
additional bound. The public reads above work without it. -/
structure Ready (a : Pool) (s : Storage.State) : Prop where
  fits : Fits storage a s
  valid : s.Valid
  narrow : readWidths a
  token : a.token < 2^160

theorem Ready.getters (h : Ready a s) : Surface.Represents fields a s :=
  represents h.fits h.valid h.narrow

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

end FormalEVM.ThreePool
