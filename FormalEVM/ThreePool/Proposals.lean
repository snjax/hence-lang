import FormalEVM.ThreePool.ProposalBindings
import FormalEVM.ThreePool.ProposalHints
import FormalEVM.ThreePool.Entry

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 12000000
set_option maxRecDepth 64000

theorem proposalEvents : proposalSet code plan :=
  proposalEventsOf proposals entries destinations (by verify_guard_paths)
    (by replay_updates storage with Events.all using [emit,commit])

end FormalEVM.ThreePool

