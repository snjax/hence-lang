import Hence.ThreePool.CreationPlan
import Hence.ThreePool.Code
namespace Hence.ThreePool
open IR.Auto.Batch
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
theorem constructorBytes : Timed.checked init code creationPlan = true ∧ init.length + 32*creationPlan.types.length ≤ 49152 := by decide +kernel
end Hence.ThreePool

