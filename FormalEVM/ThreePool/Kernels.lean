import FormalEVM.ThreePool.KernelBindings
import FormalEVM.ThreePool.KernelHints
import FormalEVM.ThreePool.Entry
import FormalEVM.IR.Auto.OffsetFlow

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 6400000
set_option maxRecDepth 64000

theorem amplification : ampQuery code plan :=
  ampQueryOf ampReads entries destinations (by decide +kernel)
    (by replay_queries [storage,ampWords,Pool.amp,amplifier])

theorem freeze : ampAction code plan :=
  ampActionOf ampStops entries destinations (by verify_write_paths)
    (by replay_events [storage,ampWords,Pool.amp,amplifier,Kernel.eval,modulus,emit])

end FormalEVM.ThreePool
