import FormalEVM.IR.Auto.Interfaces
import FormalEVM.DSL.ThreePool.Contract

namespace FormalEVM.ThreePool
open DSL.Fixed DSL.ThreePool
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- The LP token and the three coins configured by the constructor. -/
def peerAddresses (s : Pool) : List Nat :=
  [s.token,s.coins.x,s.coins.y,s.coins.z]

def peerMethods : List Header :=
  [Assets.totalSupply,Assets.issue,Assets.redeem,Assets.balanceOf,Assets.transfer,Assets.transferFrom]

theorem peerRequirements : FixedPeers peerAddresses methods ∧ Interfaces peerMethods methods := by
  verify_interfaces methods with peerAddresses and peerMethods
    [Pool.supply,Pool.funds,Pool.pay,Pool.collect,Pool.issue,Pool.redeem,
      Pool.surplus,Pool.one,Pool.quote,each,allCoins,Assets.read,Assets.move,
      emit,commit,Math.Triple.get]
    [emit,commit]

theorem fixedPeers : FixedPeers peerAddresses methods := peerRequirements.1

end FormalEVM.ThreePool
