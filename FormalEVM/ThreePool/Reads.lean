import FormalEVM.IR.Auto.Offset
import FormalEVM.ThreePool.Entry
import FormalEVM.ThreePool.ReadHints
import FormalEVM.ThreePool.Bindings

namespace FormalEVM.ThreePool
open EVM IR IR.Auto.Surface DSL.ThreePool
set_option maxHeartbeats 1800000
set_option maxRecDepth 64000

theorem readPaths : IR.Auto.Surface.check code plan (jumpdests code) fields
    (IR.Auto.FrameProof.pick tags readRows) reads = true := by
  rw [destinations]
  verify_read_paths

theorem readMeaning : IR.Auto.Surface.semantics fields reads := by replay_reads

theorem publicReads : Views code plan fields (IR.Auto.FrameProof.pick methods readRows) :=
  publicReadsOf reads entries rfl readPaths readMeaning

end FormalEVM.ThreePool
