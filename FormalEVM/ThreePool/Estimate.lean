import FormalEVM.IR.Auto.Remote.Arithmetic
import FormalEVM.ThreePool.Virtual
import FormalEVM.ThreePool.EstimateHints
namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000
theorem estimatePaths : verifyWith Remote.validate code plan (jumpdests code)
    (pick methods estimateRows) (pick tags estimateRows) [(true,estimateBody)] = true := by
  rw [destinations]
  verify_remote_paths


def estimateSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods estimateRows).length = 1 ∧ ∀ d ∈ pick methods estimateRows,
    Remote.Linked c p (Eventful.Ready virtualWords storage) storage d

theorem estimateMeaning :
    obligations (Remote.Semantics (Eventful.Ready virtualWords storage) storage)
      (pick methods estimateRows) [(true,estimateBody)] := by
  replay_remote_bool 100 [estimateBody,storage,virtualWords,ampWords,Triple.Fits,Pool.amp,Pool.supply,
    Assets.read,Assets.totalSupply,amplifier,invariantD,Math.invariantKernel]
    model [getD_mem,norm,mulDiv,rate,unit,precision,estimate,lpQuote,zipCoins,triple]

theorem estimated : estimateSet code plan :=
  Remote.certify (ts := [(true,estimateBody)]) (indices := estimateRows) entries rfl allTags
    (by decide +kernel) estimatePaths estimateMeaning

end FormalEVM.ThreePool
