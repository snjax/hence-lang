import FormalEVM.ThreePool.EventBindings
import FormalEVM.ThreePool.EventHints
import FormalEVM.ThreePool.Writes

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

theorem applyPaths : FrameProof.verify code plan (jumpdests code)
    (pick methods applying) (pick tags applying) changes = true := by
  rw [destinations]
  verify_write_paths

theorem applyMeaning : obligations (Eventful.Implements Events.all queued storage)
    (pick methods applying) changes := by
  replay_events [storage,queued,emit]

theorem applyEvents : (pick methods applying).length = applying.length ∧
    ∀ d ∈ pick methods applying, Eventful.Linked Events.all queued code plan storage d :=
  applyEventsOf changes entries rfl applyPaths applyMeaning

end FormalEVM.ThreePool
