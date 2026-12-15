import FormalEVM.ThreePool.Bindings
import FormalEVM.ThreePool.DepositHints
import FormalEVM.ThreePool.ImbalanceHints
import FormalEVM.ThreePool.Entry
import FormalEVM.IR.Auto.Remote.Sequence.Table

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000

def changeRows := depositRows ++ imbalanceRows

theorem changePaths : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods changeRows) (pick tags changeRows) [depositBody,imbalanceBody] = true := by
  rw [destinations]
  verify_sequence_paths

end FormalEVM.ThreePool
