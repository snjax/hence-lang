import FormalEVM.ThreePool.SingleHints
import FormalEVM.ThreePool.KernelBindings
import FormalEVM.ThreePool.RemoteBindings
import FormalEVM.ThreePool.Entry

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

def singleWords (a : Pool) :=
  ampWords a ∧ a.balances.Fits ∧ a.token < 2^160 ∧ a.fee < modulus

def singleRows := [9]

theorem singleNames : (pick methods singleRows).map (·.header.name) =
    ["calc_withdraw_one_coin"] := by decide +kernel

def singleSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods singleRows).length = 1 ∧ ∀ d ∈ pick methods singleRows,
    Remote.Linked c p (Eventful.Ready singleWords storage) storage d

theorem singlePaths : verifyWith Remote.validate code plan (jumpdests code)
    (pick methods singleRows) (pick tags singleRows) [(true,singleBody)] = true := by
  rw [destinations]
  verify_remote_paths

end FormalEVM.ThreePool
