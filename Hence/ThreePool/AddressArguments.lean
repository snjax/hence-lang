import Hence.IR.Auto.Batch.AddressArguments
import Hence.DSL.ThreePool.Contract

namespace Hence.ThreePool
open DSL.Fixed DSL.ThreePool
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

/-- Every outgoing address argument of this client is a participant at entry.
    Numerical amounts, the coin index and the peer reply are unrestricted. -/
theorem localArguments : LocalArguments methods := by
  verify_local_args methods with
    [Pool.supply, Pool.funds, Pool.pay, Pool.collect,
     Pool.issue, Pool.redeem, Pool.surplus, Pool.one, Pool.quote, each, allCoins,
     Assets.read, Assets.move, emit, commit, Math.Triple.get]

end Hence.ThreePool
