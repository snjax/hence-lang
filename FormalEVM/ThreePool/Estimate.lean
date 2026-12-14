import FormalEVM.IR.Auto.Remote.Arithmetic
import FormalEVM.ThreePool.Virtual
import FormalEVM.ThreePool.EstimateHints
namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000
theorem estimateName : (pick methods [2]).map (·.header.name) =
    ["calc_token_amount"] := by decide +kernel

theorem estimatePaths : verifyWith Remote.validate code plan (jumpdests code)
    (pick methods [2]) (pick tags [2]) [(true,estimateBody)] = true := by
  rw [destinations]
  verify_remote_paths


def estimateSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods [2]).length = 1 ∧ ∀ d ∈ pick methods [2],
    Remote.Linked c p (Eventful.Ready virtualWords storage) storage d

theorem estimated : estimateSet code plan := by
  apply Remote.certify (ts := [(true,estimateBody)]) (indices := [2]) entries rfl allTags
    (by decide +kernel) estimatePaths
  replay_remote_bool 100 [estimateBody,storage,virtualWords,ampWords,Triple.Fits,Pool.amp,Pool.supply,
    Assets.read,Assets.totalSupply,amplifier,invariantD,Math.invariantKernel]
    model [getD_mem,norm,mulDiv,rate,unit,precision,estimate,lpQuote,zipCoins,triple]

end FormalEVM.ThreePool
