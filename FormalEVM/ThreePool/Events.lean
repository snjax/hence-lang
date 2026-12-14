import FormalEVM.ThreePool.EventBindings
import FormalEVM.ThreePool.EventHints
import FormalEVM.ThreePool.Writes

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

theorem applyEvents : (pick methods applying).length = applying.length ∧
    ∀ d ∈ pick methods applying, Eventful.Linked Events.all queued code plan storage d :=
  applyEventsOf changes entries destinations (by verify_write_paths)
    (by replay_events [storage,queued,emit])

end FormalEVM.ThreePool
