import FormalEVM.ThreePool.RemoveBindings
import FormalEVM.ThreePool.RemoveHints
import FormalEVM.ThreePool.Entry

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

theorem removePaths : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods removeRows) (pick tags removeRows) [removeBody] = true := by
  rw [destinations]
  verify_sequence_paths

end FormalEVM.ThreePool
