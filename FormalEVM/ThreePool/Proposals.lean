import FormalEVM.ThreePool.ProposalBindings
import FormalEVM.ThreePool.ProposalHints
import FormalEVM.ThreePool.Entry

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 12000000
set_option maxRecDepth 64000

theorem proposalPaths : FrameProof.verifyWith WidthGuard.check code plan (jumpdests code)
    (pick methods scheduled) (pick tags scheduled) proposals = true := by
  rw [destinations]
  verify_guard_paths

theorem proposalMeaning : obligations (WidthGuard.Implements (Eventful.Ready (Words storage) storage)
      (Eventful.Agrees Events.all storage))
    (pick methods scheduled) proposals := by
  replay_updates storage with Events.all using [emit,commit]

theorem proposalEvents : proposalSet code plan :=
  proposalEventsOf proposals entries rfl proposalPaths proposalMeaning

end FormalEVM.ThreePool

