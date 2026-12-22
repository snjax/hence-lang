import Hence.IR.Auto.Batch.FlowEstimates
import Hence.ThreePool.Events
import Hence.ThreePool.Proposals
import Hence.ThreePool.Kernels

/-! Estimates for local actions from the same checked code and semantics
used in the linked proof. Inputs need the right selector, minimum size
and zero value. On a writable, unlocked frame satisfying the row's state
precondition, the price includes any rejection by the width checks. -/
namespace Hence.ThreePool.LocalGas
open EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof DSL.ThreePool
set_option maxRecDepth 64000

def writesChecked := Calls.flowEstimates
  (Calls.flowSchedule (indices:=admin) entries rfl allTags writePaths writeMeaning)

def applyChecked := Calls.flowEstimates
  (Calls.flowSchedule (indices:=applying) entries rfl allTags applyPaths applyMeaning)

def proposalChecked := Calls.widthEstimates
  (Calls.widthSchedule (indices:=scheduled) entries rfl allTags proposalPaths proposalMeaning)

def freezeChecked := Calls.flowEstimates
  (Calls.flowSchedule (indices:=freezeA) entries rfl allTags freezePaths freezeMeaning)

def scheduleChecked := Calls.flowEstimates
  (Calls.flowSchedule (indices:=changeA) entries rfl allTags schedulePaths scheduleMeaning)

end Hence.ThreePool.LocalGas
