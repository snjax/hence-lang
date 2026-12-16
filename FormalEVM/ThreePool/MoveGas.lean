import FormalEVM.IR.Auto.Batch.MoveEstimates
import FormalEVM.ThreePool.Sequence
import FormalEVM.ThreePool.Exchange

namespace FormalEVM.ThreePool.MoveGas
open EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof DSL.ThreePool
set_option maxRecDepth 64000

/-- Reuse the exact semantics and byte checks of the sequence certificate.
An unconditional transfer schedule would exclude the zero-surplus paths. -/
theorem funded : Calls.moveRows code plan (Eventful.Ready remoteWords storage) storage
    (pick methods sequenceRows) [withdrawBody] Calls.optionalMoves :=
  Calls.moveSchedule (indices:=sequenceRows) entries rfl allTags sequencePaths sequenceMeaning
    Calls.optionalMoves

def checked := Calls.moveEstimates funded

/-- Exchange may read the inbound balance both before and after collection.
    The same price tree includes both the measured and nominal input paths. -/
def tradeChecked := Calls.moveEstimates
  (Calls.moveSchedule (indices:=tradeRows) entries rfl allTags tradePaths
    (tradeMeaning tradeRejected tradeAdmitted) Calls.optionalMoves)

end FormalEVM.ThreePool.MoveGas
