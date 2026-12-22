import Hence.IR.Auto.Batch.JournalLeaf
import Hence.ThreePool.ReadGas
import Hence.ThreePool.Ready

/-! Assemble the price table from the read schedules used by the compiler.
    The rows share one verified ledger, including their supply predictions. -/
namespace Hence.ThreePool.ReadGas.Shares
open IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof DSL.ThreePool
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

def selected := virtualRows ++ estimateRows ++ singleRows
def hints := traces ++ [(true,estimateBody)] ++ [(true,singleBody)]
def prices (client image : EVM.Bytes) := peer.table client plan methods selected hints image

theorem allFunded : Calls.pricedRows code plan Ready storage (pick methods selected) hints := by
  have estimate := Calls.pricedSchedule (indices := estimateRows) entries rfl allTags
    estimatePaths estimateMeaning
  have one := Calls.pricedSchedule (indices := singleRows) entries rfl allTags
    singlePaths (singleMeaningOfMachine singleAdmitted)
  exact ((funded.narrow (pre := Ready) (by intro a t h; pool_widths h)).join
    (estimate.narrow (by intro a t h; pool_widths h))).join
    (one.narrow (by intro a t h; pool_widths h))

end Hence.ThreePool.ReadGas.Shares
