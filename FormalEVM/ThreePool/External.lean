import FormalEVM.ThreePool.Peers
import FormalEVM.ThreePool.Lifetime

namespace FormalEVM.ThreePool
open DSL.ThreePool IR.Auto.Batch.Timed

/-- A supported image at each constructor-selected peer gives a receipt for
every direct transaction, with arbitrary calldata and gas. The receipt can
be a revert or an exception. No token economics are assumed. -/
theorem totalWithPeers :
    TotalWithRegistry ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peerAddresses :=
  certified.totalWithRegistry fixedPeers

end FormalEVM.ThreePool
