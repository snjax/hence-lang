import FormalEVM.World.Straight
import FormalEVM.Proof.Segments

namespace FormalEVM.World.Execution.Straight
variable {p : Process} {cost : Nat} {b : EVM.Frame} {s : EVM.Storage.State}

theorem storage (path : EVM.Storage.Plain (image p) (Pure.input p.env)
    (context p.journal p.env) p.cpu (project p.journal p.env.owner) cost b s) :
    Straight p cost (applyStorage p cost b s) :=
  ⟨Path.storage path,storage_short path,rfl,rfl⟩

theorem unchanged (path : EVM.Storage.Plain (image p) (Pure.input p.env)
    (context p.journal p.env) p.cpu (project p.journal p.env.owner) cost b
    (project p.journal p.env.owner)) :
    Straight p cost (next p cost b p.journal) := by
  simpa only [applyStorage,patch_project,next] using storage path

end FormalEVM.World.Execution.Straight
