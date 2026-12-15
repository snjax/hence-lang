import FormalEVM.IR.Auto.GroupReady
import FormalEVM.ThreePool.Projection
import FormalEVM.ThreePool.All

/-! The common record invariant supplies every method in the checked
dispatch partition. No method numbers or width predicates are repeated. -/
namespace FormalEVM.ThreePool
open EVM IR.Auto IR.Auto.FrameProof DSL.ThreePool

set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

theorem Ready.supplied : Coverage.Supplied Ready storage groups := by
  supply_groups groups with h =>
    first | exact h.getters | exact h.fits | exact ⟨h.fits, h.words⟩ | pool_widths h

theorem readyMethods :
    ∀ d ∈ methods, ∃ g ∈ groups, d ∈ pick methods g.indices ∧
      Coverage.LinkedFrom Ready code plan storage Events.all g.mode d :=
  complete.fromReady Ready.supplied

end FormalEVM.ThreePool
