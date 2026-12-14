import FormalEVM.World.ExecutionStorage
import FormalEVM.IR.Bounded

namespace FormalEVM.World.Execution
open Calls

variable {j : State} {f : Frame} {code : Bytes} {cap : Nat} {rev : Bool}
  {data : Bytes} {s : EVM.Storage.State}

/-- Exact threshold (including any SSTORE stipend guard) and charge.
    The journal includes logs, refunds and the warmed slots. -/
def LocalReceipt (j : State) (f : Frame) (cap : Nat) (rev : Bool)
    (data : Bytes) (s : EVM.Storage.State) : Prop :=
  ∃ cost need, cost ≤ need ∧ need ≤ cap ∧
    run j f = some (if f.gas < need then ⟨j,.exception,0,[]⟩
      else ⟨patch j f.owner s,if rev then .reverted data else .returned data,f.gas-cost,[]⟩)

theorem localReceipt (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (path : IR.Finished code (Pure.input f) (context j f) (project j f.owner) cap rev data s) :
    LocalReceipt j f cap rev data s := by
  obtain ⟨cost,need,price,bound,h⟩ := path
  refine ⟨cost,need,price,bound,?_⟩
  have eq : localRun j f = if f.gas < need then (.exception,project j f.owner)
      else (.done rev data (f.gas-cost),s) := by rw [localRun,img,EVM.Storage.run,h]
  exact (of_storage native eq (by split <;> simp [observe,Pure.observed])).1

theorem localException (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (path : EVM.Storage.run code (Pure.input f) (context j f) f.gas (project j f.owner) =
      (.exception,project j f.owner)) :
    run j f = some ⟨j,.exception,0,[]⟩ := by
  have eq : localRun j f = (.exception,project j f.owner) := by rw [localRun,img,path]
  exact (of_storage native eq (by simp [observe,Pure.observed])).1

end FormalEVM.World.Execution
