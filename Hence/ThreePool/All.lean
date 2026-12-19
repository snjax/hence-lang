import Hence.ThreePool.Deposit
import Hence.ThreePool.Imbalance
import Hence.ThreePool.Estimate
import Hence.ThreePool.Exchange
import Hence.ThreePool.SingleExit
import Hence.ThreePool.Remove
import Hence.ThreePool.Kernels
import Hence.ThreePool.Prices
import Hence.ThreePool.Reads
import Hence.ThreePool.Writes
import Hence.ThreePool.Proposals
import Hence.ThreePool.Events
import Hence.ThreePool.Remote
import Hence.ThreePool.Sequence
import Hence.IR.Auto.Collect

namespace Hence.ThreePool
open EVM IR IR.Auto DSL.ThreePool
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

-- The engine reads the replay mode, row numbers and preconditions from the
-- type of each certificate. It checks the resulting partition against the DSL.
certify_entries groups, complete for Pool using
    (code, plan, storage, Events.all, methods, entries) from [
  amplification.2, virtual.2, estimated.2, deposited.2, prices.2, swapped.2, removal.2,
  unbalanced.2, singleViewed.2, singleRemoved.2, schedule.2, freeze.2, proposalEvents.2,
  applyEvents.2, localWrites.2, remotes.2, sequences.2, publicReads]

theorem dispatch : Coverage.Dispatch code plan storage Events.all methods groups :=
  complete.dispatch

end Hence.ThreePool
