import FormalEVM.IR.Auto.Batch.MoveEstimates
import FormalEVM.ThreePool.Sequence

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

end FormalEVM.ThreePool.MoveGas
