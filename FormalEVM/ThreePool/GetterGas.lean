import FormalEVM.IR.Auto.Batch.GetterGas
import FormalEVM.ThreePool.Reads

namespace FormalEVM.ThreePool.GetterGas
open IR.Auto.Batch.Timed DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 1800000

def checked := Calls.getterEstimates methods readRows entries rfl readPaths readMeaning allTags rfl

end FormalEVM.ThreePool.GetterGas
