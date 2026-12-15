import FormalEVM.IR.Auto.Batch.Roles
import FormalEVM.ThreePool.Peers

namespace FormalEVM.ThreePool
open DSL.Fixed DSL.ThreePool

def lpMethods : List Header := [Assets.totalSupply, Assets.issue, Assets.redeem]
def coinMethods : List Header := [Assets.balanceOf, Assets.transfer, Assets.transferFrom]
def roles := [lpMethods, coinMethods, coinMethods, coinMethods]

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

/-- Check the pair (target, full header) at each possible request site,
including continuations reached after an arbitrary answer. -/
theorem routed : Routes roles peerAddresses methods := by
  verify_routes methods with peerAddresses and roles
    [lpMethods, coinMethods, Pool.supply, Pool.funds, Pool.pay, Pool.collect,
     Pool.issue, Pool.redeem, Pool.surplus, Pool.one, Pool.quote, each, allCoins,
     Assets.read, Assets.move, emit, commit, Math.Triple.get]

end FormalEVM.ThreePool
