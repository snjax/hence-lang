import FormalEVM.ThreePool.CreationBytes
import FormalEVM.ThreePool.Preservation
import FormalEVM.IR.Auto.Batch.Replay

namespace FormalEVM.ThreePool
open EVM IR.Auto DSL.ThreePool
set_option maxHeartbeats 2000000
set_option maxRecDepth 64000

theorem constructorVerified :
    Batch.Timed.Verified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds := by
  refine ⟨constructorBytes.1, constructorBytes.2, by decide +kernel, ?_⟩
  replay_constructor creationPlan, DSL.ThreePool.init, storage, 21 with [Bounds, readWidths, triple, zeros]

end FormalEVM.ThreePool
