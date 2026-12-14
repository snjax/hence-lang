import FormalEVM.ThreePool.Entry
import FormalEVM.ThreePool.ReadHints
import FormalEVM.IR.Auto.ReadTable

namespace FormalEVM.ThreePool
open EVM IR IR.Auto.Surface DSL.ThreePool
set_option maxHeartbeats 1800000
set_option maxRecDepth 64000

/-- Public storage projection. Private slots and future extensions stay arbitrary. -/
def fields : List (FieldRead Pool) := [
  array "coins" 0 3 .address (·.coins.get),
  array "balances" 3 3 .uint (·.balances.get),
  scalar "fee" 6 .uint (·.fee),
  scalar "admin_fee" 7 .uint (·.adminFee),
  scalar "owner" 8 .address (·.owner),
  scalar "initial_A" 10 .uint (·.initialA),
  scalar "future_A" 11 .uint (·.futureA),
  scalar "initial_A_time" 12 .uint (·.initialTime),
  scalar "future_A_time" 13 .uint (·.futureTime),
  scalar "admin_actions_deadline" 14 .uint (·.feeDeadline),
  scalar "transfer_ownership_deadline" 15 .uint (·.ownerDeadline),
  scalar "future_fee" 16 .uint (·.futureFee),
  scalar "future_admin_fee" 17 .uint (·.futureAdminFee),
  scalar "future_owner" 18 .address (·.futureOwner)]

theorem publicReads : Views code plan fields (methods.drop 24) := by
  refine Auto.Surface.link (ts:=reads) (ds:=methods) (tags:=Examples.ThreePoolRouter.plan.methods.map Bucket.Method.tag)
    entries destinations ?_ ?_ ?_ rfl
  · decide +kernel
  · replay_reads
  · exact Auto.Surface.bindMaps (get := DSL.Fixed.Endpoint.header)
      (key := DSL.Fixed.Header.canonical) (xs := methods) Examples.ThreePoolRouter.wired (by decide +kernel)

end FormalEVM.ThreePool
