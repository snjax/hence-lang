import FormalEVM.IR.Auto.ActionTable
import FormalEVM.ThreePool.FlowHints
import FormalEVM.ThreePool.Entry
namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

def storage (a : Pool) : List Nat :=
  [a.coins.x,a.coins.y,a.coins.z,a.balances.x,a.balances.y,a.balances.z,
   a.fee,a.adminFee,a.owner,a.token,a.initialA,a.futureA,a.initialTime,a.futureTime,
   a.feeDeadline,a.ownerDeadline,a.futureFee,a.futureAdminFee,a.futureOwner,
   if a.killed then 1 else 0,a.killDeadline]

def admin : List Nat := [15,18,22,23]

theorem names : (pick methods admin).map (·.header.name) =
    ["revert_new_parameters","revert_transfer_ownership","kill_me","unkill_me"] := by
  decide +kernel

theorem localWrites : (pick methods admin).length = admin.length ∧
    ∀ d ∈ pick methods admin, Linked code plan storage d := by
  refine FrameProof.certify (P := Implements storage) (ts := writes)
    (tags := Examples.ThreePoolRouter.plan.methods.map Bucket.Method.tag)
    entries destinations ?_ ?_ ?_ ?_ (fun h m s id ok imp => FrameProof.link h m s id ok imp)
  · exact Surface.bindMaps (get := DSL.Fixed.Endpoint.header)
      (key := DSL.Fixed.Header.canonical) (xs := methods) Examples.ThreePoolRouter.wired (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · replay_writes [storage,commit]

end FormalEVM.ThreePool
