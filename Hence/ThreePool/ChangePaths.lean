import Hence.ThreePool.Bindings
import Hence.ThreePool.DepositHints
import Hence.ThreePool.ImbalanceHints
import Hence.ThreePool.Entry
import Hence.IR.Auto.Remote.Sequence.Table

namespace Hence.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000

def changeRows := depositRows ++ imbalanceRows

theorem changePaths : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods changeRows) (pick tags changeRows) [depositBody,imbalanceBody] = true := by
  rw [destinations]
  verify_sequence_paths

end Hence.ThreePool
