import FormalEVM.ThreePool.SequenceBindings
import FormalEVM.ThreePool.SequenceHints
import FormalEVM.ThreePool.Entry

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

theorem sequencePaths : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods sequenceRows) (pick tags sequenceRows) [withdrawBody] = true := by
  rw [destinations]
  verify_sequence_paths

end FormalEVM.ThreePool
