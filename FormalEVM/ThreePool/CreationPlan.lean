-- Generated from the DSL constructor. Checked against both source and bytecode.
import FormalEVM.IR.Auto.Batch.Timed

namespace FormalEVM.ThreePool

def creationPlan : IR.Auto.Batch.Timed.Plan where
  types := [.address, .address, .address, .address, .address, .uint, .uint, .uint]
  nonzero := [1, 2, 3]
  slot := 20
  delay := 5184000
  writes := [⟨8, .arg 0⟩, ⟨0, .arg 1⟩, ⟨1, .arg 2⟩, ⟨2, .arg 3⟩, ⟨9, .arg 4⟩, ⟨10, .arg 5⟩, ⟨11, .arg 5⟩, ⟨6, .arg 6⟩, ⟨7, .arg 7⟩]

end FormalEVM.ThreePool
