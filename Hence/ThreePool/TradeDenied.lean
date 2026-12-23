import Hence.ThreePool.Trade
import Hence.IR.Auto.Remote.Sequence.DeniedPair

namespace Hence.ThreePool
open IR.Auto.FrameProof.Remote.Sequence DSL.ThreePool
set_option maxHeartbeats 1800000
set_option maxRecDepth 64000

theorem tradeRejected : ∀ u v, u < 2^256 → v < 2^256 → ¬ distinct 3 u v → tradeCase u v := by
  unfold tradeCase
  deny_index_pair 3 Pool.killed [tradeBodies]

end Hence.ThreePool

