import FormalEVM.World.GateTree
import FormalEVM.World.Reject

/-! Invert recorded executions by their exit status. Only prune branches whose
    actual exit is incompatible with success. Every other path, including an
    arbitrary external continuation, remains a separate Lean goal. -/
namespace FormalEVM.IR.Auto
open World.Execution

theorem impossibleExit {a o : Outcome} (eq : some a = some o)
    (ok : o.exit.success = true) (failed : a.exit.success = false) : False := by
  cases eq
  exact Bool.false_ne_true (failed.symm.trans ok)

theorem impossibleRejection {j : State} {p : Process} {cost : Nat} {o : Outcome}
    (eq : Gate.rejected j p cost = some o) (ok : o.exit.success = true) : False := by
  unfold Gate.rejected at eq
  split at eq <;> exact impossibleExit eq ok rfl

macro "prune_failures " path:ident " with " ok:ident : tactic =>
  `(tactic|
    (repeat' first
      | exact (impossibleRejection $path $ok).elim
      | exact (impossibleExit $path $ok (by first | rfl | exact Gate.refusal_failed _ _)).elim
      | split at $path:ident))

end FormalEVM.IR.Auto
