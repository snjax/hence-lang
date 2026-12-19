import Hence.ThreePool.CreationBytes
import Hence.ThreePool.Preservation
import Hence.IR.Auto.Batch.Replay

namespace Hence.ThreePool
open EVM IR.Auto DSL.ThreePool
set_option maxHeartbeats 2000000
set_option maxRecDepth 64000

theorem constructorVerified :
    Batch.Timed.Verified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds := by
  verify_constructor using constructorBytes with [readWidths, triple, zeros]

end Hence.ThreePool
