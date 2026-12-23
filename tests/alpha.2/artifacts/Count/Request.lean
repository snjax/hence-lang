import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem delivered : Delivery :=
  ⟨_, _, _, _, _, FixedRequest.certified, FixedRequest.total,
    IR.Auto.Batch.Timed.FixedNetwork.deployments FixedRequest.certified,
    FixedRequest.interactions, FixedRequest.tails, FixedRequest.certified.frame,
    fun _ h => h.2, fun _ _ h => h.2.2.2⟩
#print axioms delivered
end Hence.Request
