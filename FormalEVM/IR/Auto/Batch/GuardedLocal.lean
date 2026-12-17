import FormalEVM.IR.Auto.Batch.PairMixedTotal
import FormalEVM.IR.Auto.ServiceAdmits

namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run

/-- A call-free root with a different storage owner has a receipt and
    preserves this account's persistent slots, even on revert or discard. -/
theorem Request.externalLocal {j : State} {i : Request} {addr : Address}
    (away : i.frame.owner ≠ addr) (native : Calls.precompile i.frame.codeAt = false)
    (leaf : World.Execution.Coverage.localOnly (j.ledger.code i.frame.codeAt) = true) :
    ∃ o, run (i.credit j) i.frame = some o ∧
      (project (i.settle j o) addr).current = (project j addr).current := by
  have image := congrFun (i.images j) i.frame.codeAt
  obtain ⟨o,ran⟩ := World.Execution.Coverage.local_total (f := i.frame) leaf image native
  have off := FrameProof.Remote.Off.unobserved ran
    (World.Execution.Coverage.local_quiet leaf image ran)
  refine ⟨o,ran,?_⟩
  simp only [project, (i.settled j o).2, Attempt.finish]
  split
  · split
    · exact (off addr away.symm).trans (congrFun (i.slots j) addr)
    · exact congrFun (i.opened j).2 addr
  · exact congrFun (i.opened j).2 addr

end FormalEVM.IR.Auto.ServiceReplay
