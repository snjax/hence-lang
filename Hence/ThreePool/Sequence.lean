import Hence.IR.Auto.Remote.Sequence.Replay
import Hence.ThreePool.SequencePaths

namespace Hence.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 12000000
set_option maxRecDepth 64000

theorem sequenceMeaning : obligations
    (Remote.Sequence.Semantics (Eventful.Ready remoteWords storage) storage)
    (pick methods sequenceRows) [withdrawBody] := by
  replay_sequence [withdrawBody,storage,remoteWords,Math.Triple.Fits,Math.Triple.get,
    Pool.surplus,Pool.funds,Pool.pay,Assets.read,Assets.balanceOf,Assets.move,Assets.transfer,allCoins,commit]

theorem sequences : sequenceSet code plan :=
  sequenceSetOf [withdrawBody] entries rfl sequencePaths sequenceMeaning

end Hence.ThreePool
