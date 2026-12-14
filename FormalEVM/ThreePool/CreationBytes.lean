import FormalEVM.ThreePool.CreationPlan
import FormalEVM.ThreePool.Code
namespace FormalEVM.ThreePool
open IR.Auto.Batch
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
theorem constructorBytes : Timed.checked init code creationPlan = true ∧ init.length + 32*creationPlan.types.length ≤ 49152 := by decide +kernel
end FormalEVM.ThreePool

