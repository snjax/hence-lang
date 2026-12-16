import FormalEVM.IR.Auto.Remote.Sequence.Receipt
import FormalEVM.ThreePool.SingleWrite
import FormalEVM.ThreePool.ChangePaths

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
open IR.Auto.FrameProof.Remote IR.Auto.FrameProof.Remote.Sequence
set_option maxHeartbeats 36000000
set_option maxRecDepth 64000

def depositSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods depositRows).length = 1 ∧ ∀ d ∈ pick methods depositRows,
    Remote.Sequence.Linked c p (Eventful.Ready singleWriteWords storage) storage d

theorem depositPaths : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods depositRows) (pick tags depositRows) [depositBody] = true :=
  Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp changePaths).1,rfl⟩

theorem unpackEach {α : Type} (f : Nat → DSL.Fixed.Flow Nat) (k : Triple → DSL.Fixed.Flow α) :
    DSL.Fixed.Flow.bind (each f) k =
      DSL.Fixed.Flow.bind (f 0) (fun x => DSL.Fixed.Flow.bind (f 1) (fun y =>
        DSL.Fixed.Flow.bind (f 2) (fun z => k ⟨x,y,z⟩))) := by
  simp only [each,Bind.bind,Pure.pure,flowAssoc,DSL.Fixed.Flow.bind]

theorem depositMeaning : obligations
    (Remote.Sequence.Semantics (Eventful.Ready singleWriteWords storage) storage)
    (pick methods depositRows) [depositBody] := by
  replay_batch_entry 3 Pool.killed using depositBody storage
    with [singleWriteWords,ampWords,remoteWords,Triple.Fits]
    trace_rules [amplifier,invariantD,Math.invariantKernel]
    model [triple,Pool.amp,Pool.supply,Assets.read,Assets.totalSupply,lpRate,mulDiv,Triple.get]
    initial_rules [getD_mem,norm,zipCoins,perCoin,Triple.get,mulDiv,unit,rate,precision]
    collect_rules unpackEach Triple.get [Pool.collect,Assets.transferFrom,Assets.move,Pool.funds,Assets.read,Assets.balanceOf]
    arith_rules mint [lpRate,lpQuote,settle,getD_mem,norm,zipCoins,perCoin,Triple.get,mulDiv,
      unit,rate,precision,charge,feeDenominator]
    post_rules [Pool.issue,Assets.issue,Assets.move]
    events [emit,DSL.ThreePool.words,Events.deposit]

theorem deposited : depositSet code plan := by
  apply Remote.Sequence.certify (ts := [depositBody]) (indices := depositRows) entries rfl allTags
    (by decide +kernel) depositPaths
  exact depositMeaning

end FormalEVM.ThreePool
