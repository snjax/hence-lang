import FormalEVM.Liquidity.Complete
import FormalEVM.Liquidity.TransferReceipt
import FormalEVM.Liquidity.Creation
import FormalEVM.Liquidity.ViewWorld

namespace FormalEVM.Liquidity
open World World.Execution DSL.Examples.Liquidity
set_option maxRecDepth 12000
set_option maxHeartbeats 260000

/-- Observations are empty and the checkpoint is intact even on an
    exceptional halt before reaching the revert instruction. -/
def Rejects (j : State) (f : Frame) :=
  ∃ cost, run j f = if f.gas < cost then some ⟨j,.exception,0,[]⟩
    else some ⟨j,.reverted [],f.gas-cost,[]⟩

def ViewSpec (q : View.Query) (s : DSL.State) (j : State) (f : Frame) :=
  ∃ n, (method q.method).output = .uint ∧ n < 2^256 ∧
    (∀ out next, Admits q.method f s [] out next ↔ out = {result := .success n} ∧ next = s) ∧
    run j f = some (q.receipt j f n) ∧ (q.receipt j f n).pending.ledger = j.ledger

/-- Rejected preconditions, prohibited writes in a static frame, and
    settlement attempts have distinct, exhaustive postconditions. -/
inductive WriteSpec (t : Job) (k : Scopes) (z : System) (j : State) (f : Frame) : Prop
  | denied (bad : ¬ t.allowed f z.pool)
      (spec : Admits t.api f z.pool [] {result := .failure .empty} z.pool)
      (exec : Rejects j f)
  | readonly (ok : t.allowed f z.pool) (ro : f.readOnly = true)
      (spec : Admits t.api f z.pool [] {result := .failure .staticViolation} z.pool)
      (exec : run j f = some ⟨j,.exception,0,[]⟩)
  | execute (ok : t.allowed f z.pool) (rw : f.readOnly = false)
      (exec : Job.Rollback j f ∨ t.Success k z j f)
      (progress : j.depth + 1 ≤ 1024 →
        Funded z.left z.right (t.plan f z.pool).trace →
        ∀ gas, t.cost j f z.pool + (Order.reserve + Job.finalBudget) ≤ gas → t.Success k z j {f with gas})

structure UnitsSpec (s : DSL.State) (j : State) (f : Frame) : Prop where
  outcome : ∃ out, run j f = some out ∧
    ((out.pending = j ∧ out.exit.success = false) ∨ ∃ t, LP.Receipt j f s out t)
  exactRun : LP.Agrees j f (if f.sender.val ≠ 0 ∧ LP.toAccount f ≠ 0 ∧ LP.toAccount f ≠ 256 ∧
      LP.quantity f ≤ U s f.sender.val then
      if f.readOnly then .fault
      else .commit (LP.post (project j f.owner) (context j f) (LP.toAccount f) (LP.quantity f))
    else .reject)
  progress : f.readOnly = false → f.sender.val ≠ 0 → LP.toAccount f ≠ 0 →
    LP.toAccount f ≠ 256 → LP.quantity f ≤ U s f.sender.val →
    ∃ cost need, cost ≤ need ∧ ∀ gas, need ≤ gas →
      run j {f with gas} = some
        ⟨patch j f.owner (LP.post (project j f.owner) (context j f) (LP.toAccount f) (LP.quantity f)),
         .returned (EVM.write 32 1),gas-cost,[]⟩

inductive Response (k : Scopes) (z : System) (j : State) (f : Frame) : Method → Prop
  | read (q : View.Query) (spec : ViewSpec q z.pool j f) : Response k z j f q.method
  | units (spec : UnitsSpec z.pool j f) : Response k z j f .transfer
  | write (t : Job) (spec : WriteSpec t k z j f) : Response k z j f t.api

/-- The runtime argument appears as the actual code fetched by the world
    interpreter. Lock enforcement and ABI rejection have no custody, key
    separation or token assumptions, even for arbitrary intermediate states. -/
structure Implements (runtime : EVM.Bytes) : Prop where
  rejects : ∀ (j : State) (f : Frame), AtPool f → j.ledger.code 256 = runtime →
    (¬ Free j f ∨ ∀ m, ¬ Decodes m (Pure.input f)) → Rejects j f
  unique : ∀ (i : EVM.Input) (m n : Method), Decodes m i → Decodes n i → m = n
  responds : ∀ (k : Scopes) (z : System) (j : State) (f : Frame) (m : Method),
    AtPool f → j.ledger.code 256 = runtime →
    j.ledger.code 30 = Token.code → j.ledger.code 40 = Token.code →
    Represents (project j 256) z.pool →
    Token.Represents k.left (project j 30) z.left →
    Token.Represents k.right (project j 40) z.right →
    Custody z.pool z.left z.right → Tracked k f.sender.val →
    Free j f → Decodes m (Pure.input f) → Response k z j f m

end FormalEVM.Liquidity
