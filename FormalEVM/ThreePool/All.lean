import FormalEVM.ThreePool.Deposit
import FormalEVM.ThreePool.Imbalance
import FormalEVM.ThreePool.Estimate
import FormalEVM.ThreePool.Exchange
import FormalEVM.ThreePool.SingleExit
import FormalEVM.ThreePool.Remove
import FormalEVM.ThreePool.Kernels
import FormalEVM.ThreePool.Prices
import FormalEVM.ThreePool.Reads
import FormalEVM.ThreePool.Writes
import FormalEVM.ThreePool.Proposals
import FormalEVM.ThreePool.Events
import FormalEVM.ThreePool.Remote
import FormalEVM.ThreePool.Sequence
import FormalEVM.IR.Auto.Coverage

namespace FormalEVM.ThreePool
open EVM IR IR.Auto DSL.ThreePool
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

/-- Each DSL row is assigned exactly one replay mode, with its word bounds.
The entry table is taken from the final bytes, independent of this grouping. -/
def groups : List (Coverage.Group Pool) := [
  ⟨quoteA, .query ampWords [13,12,11,10]⟩,
  ⟨[1], .remote virtualWords⟩,
  ⟨[2], .remote virtualWords⟩,
  ⟨[3], .sequence singleWriteWords⟩,
  ⟨quoteRows, .query quoteWords quoteSlots⟩,
  ⟨tradeRows, .sequence tradeWords⟩,
  ⟨removeRows, .sequence removeWords⟩,
  ⟨[8], .sequence singleWriteWords⟩,
  ⟨singleRows, .remote singleWords⟩,
  ⟨singleWriteRows, .sequence singleWriteWords⟩,
  ⟨changeA, .emit ampWords⟩,
  ⟨freezeA, .emit ampWords⟩,
  ⟨scheduled, .narrow⟩,
  ⟨applying, .emit queued⟩,
  ⟨admin, .write⟩,
  ⟨remoteRows, .remote remoteWords⟩,
  ⟨sequenceRows, .sequence remoteWords⟩,
  ⟨List.range' 24 14, .getter fields⟩]

theorem complete : Coverage.Complete code plan storage Events.all methods groups :=
  Coverage.verify entries (by decide +kernel)
    ⟨amplification.2,virtual.2,estimated.2,deposited.2,prices.2,swapped.2,removal.2,
     unbalanced.2,singleViewed.2,singleRemoved.2,schedule.2,freeze.2,proposalEvents.2,
     applyEvents.2,localWrites.2,remotes.2,sequences.2,publicReads,trivial⟩

theorem dispatch : Coverage.Dispatch code plan storage Events.all methods groups :=
  complete.dispatch

end FormalEVM.ThreePool
