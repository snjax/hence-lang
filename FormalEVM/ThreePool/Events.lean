import FormalEVM.IR.Auto.EventReplay
import FormalEVM.ThreePool.EventHints
import FormalEVM.ThreePool.Writes

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

/-- Exactly the queued words that the actions may expose in their ABI logs. -/
def queued (a : Pool) := a.futureFee < 2^256 ∧ a.futureAdminFee < 2^256 ∧ a.futureOwner < 2^160

def applying : List Nat := [14,17]

theorem applyingNames : (pick methods applying).map (·.header.name) =
    ["apply_new_fee","apply_transfer_ownership"] := by decide +kernel

theorem applyEvents : (pick methods applying).length = applying.length ∧
    ∀ d ∈ pick methods applying, Eventful.Linked Events.all queued code plan storage d := by
  refine FrameProof.certify (P := Eventful.Implements Events.all queued storage) (ts := changes)
    (tags := Examples.ThreePoolRouter.plan.methods.map Bucket.Method.tag)
    entries destinations ?_ ?_ ?_ ?_ (fun h m s id ok imp => Eventful.link h m s id ok imp)
  · exact Surface.bindMaps (get := DSL.Fixed.Endpoint.header)
      (key := DSL.Fixed.Header.canonical) (xs := methods) Examples.ThreePoolRouter.wired (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · replay_events [storage,queued,emit]

end FormalEVM.ThreePool
