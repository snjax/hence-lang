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

/-- It suffices to check the entry points used by all requests in the DSL.
For example, this leaves out metadata updates on the LP contract. -/
theorem totalWithInterfaces :
    TotalWithChecks (IR.Auto.FrameProof.Remote.InterfacesOn peerMethods)
      ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peerAddresses :=
  certified.totalWithInterfaces fixedPeers peerRequirements.2

end FormalEVM.ThreePool
