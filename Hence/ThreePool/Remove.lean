import Hence.IR.Auto.Remote.Sequence.Replay
import Hence.ThreePool.RemovePaths

namespace Hence.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 12000000
set_option maxRecDepth 64000

theorem removeMeaning : obligations
    (Remote.Sequence.Semantics (Eventful.Ready removeWords storage) storage)
    (pick methods removeRows) [removeBody] := by
  replay_sequence_math [removeBody,storage,removeWords,remoteWords,Math.Triple.Fits,Math.Triple.get,
    Pool.supply,Pool.redeem,Pool.pay,Assets.read,Assets.totalSupply,Assets.redeem,Assets.move,
    Assets.transfer,each,triple,DSL.ThreePool.words,emit,Math.zipCoins,Math.mulDiv,DSL.Fixed.insist] model [DSL.Fixed.Event.named]

theorem removal : removeSet code plan := by
  apply removeSetOf [removeBody] entries rfl removePaths
  exact removeMeaning

end Hence.ThreePool
