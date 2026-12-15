import FormalEVM.IR.Auto.Offset
import FormalEVM.ThreePool.Entry
import FormalEVM.ThreePool.ReadHints
import FormalEVM.ThreePool.Bindings

namespace FormalEVM.ThreePool
open EVM IR IR.Auto.Surface DSL.ThreePool
set_option maxHeartbeats 1800000
set_option maxRecDepth 64000

theorem publicReads : Views code plan fields (IR.Auto.FrameProof.pick methods readRows) :=
  publicReadsOf reads entries destinations (by verify_read_paths) (by replay_reads)

end FormalEVM.ThreePool
