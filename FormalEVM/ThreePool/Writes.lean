import FormalEVM.ThreePool.Bindings
import FormalEVM.ThreePool.FlowHints
import FormalEVM.ThreePool.Entry
namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

theorem localWrites : (pick methods admin).length = admin.length ∧
    ∀ d ∈ pick methods admin, Linked code plan storage d :=
  localWritesOf writes entries destinations (by decide +kernel) (by replay_writes [storage,commit])

end FormalEVM.ThreePool
