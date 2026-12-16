import FormalEVM.IR.Auto.Remote.Sequence.Batch
import FormalEVM.ThreePool.SingleWrite
import FormalEVM.ThreePool.ChangePaths

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
open IR.Auto.FrameProof.Remote IR.Auto.FrameProof.Remote.Sequence
set_option maxHeartbeats 36000000
set_option maxRecDepth 64000

def imbalanceSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods imbalanceRows).length = 1 ∧ ∀ d ∈ pick methods imbalanceRows,
    Remote.Sequence.Linked c p (Eventful.Ready singleWriteWords storage) storage d

theorem imbalancePaths : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods imbalanceRows) (pick tags imbalanceRows) [imbalanceBody] = true :=
  (Bool.and_eq_true_iff.mp changePaths).2

theorem imbalanceMeaning : obligations
    (Remote.Sequence.Semantics (Eventful.Ready singleWriteWords storage) storage)
    (pick methods imbalanceRows) [imbalanceBody] := by
  replay_batch_exit Pool.killed using imbalanceBody storage
    with [singleWriteWords,ampWords,remoteWords,Triple.Fits]
    trace_rules [amplifier,invariantD,Math.invariantKernel]
    model [triple,Pool.amp,Pool.supply,Assets.read,Assets.totalSupply]
    arith_rules burn [lpRate,lpQuote,settle,getD_mem,norm,zipCoins,perCoin,Triple.get,mulDiv,
      unit,rate,precision,charge,feeDenominator]
    post_rules [Pool.redeem,Assets.redeem,Assets.move,allCoins,Pool.pay,Assets.transfer,Triple.get]
    events [emit,DSL.ThreePool.words,Events.imbalance]

theorem unbalanced : imbalanceSet code plan := by
  apply Remote.Sequence.certify (ts := [imbalanceBody]) (indices := imbalanceRows) entries rfl allTags
    (by decide +kernel) imbalancePaths
  exact imbalanceMeaning

end FormalEVM.ThreePool

