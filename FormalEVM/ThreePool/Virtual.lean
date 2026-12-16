import FormalEVM.ThreePool.VirtualHints
import FormalEVM.ThreePool.KernelBindings
import FormalEVM.ThreePool.RemoteBindings
import FormalEVM.ThreePool.Entry
import FormalEVM.IR.Auto.Calculations

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

def virtualWords (a : Pool) := ampWords a ∧ a.balances.Fits ∧ a.token < 2^160

def virtualSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods virtualRows).length = 1 ∧ ∀ d ∈ pick methods virtualRows,
    Remote.Linked c p (Eventful.Ready virtualWords storage) storage d

theorem virtualPaths : verifyWith Remote.validate code plan (jumpdests code)
    (pick methods virtualRows) (pick tags virtualRows) [(true,virtualBody)] = true := by
  rw [destinations]
  verify_remote_paths

theorem virtualMeaning :
    obligations (Remote.Semantics (Eventful.Ready virtualWords storage) storage)
      (pick methods virtualRows) [(true,virtualBody)] := by
  replay_remote_math [virtualBody,storage,virtualWords,ampWords,Triple.Fits,Pool.amp,Pool.supply,
    Assets.read,Assets.totalSupply,amplifier,invariantD,Math.invariantKernel]
    model [getD_mem,norm,mulDiv,rate,unit,precision]

theorem virtual : virtualSet code plan :=
  Remote.certify (ts := [(true,virtualBody)]) (indices := virtualRows) entries rfl allTags
    (by decide +kernel) virtualPaths virtualMeaning

end FormalEVM.ThreePool
