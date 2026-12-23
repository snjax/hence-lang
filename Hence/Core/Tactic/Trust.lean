import Hence.Core.Tactic.Solver

/-! What a proof may rest on: the logic of Lean, results of compiled code and answers of a solver.

The last two are axioms, and anybody can write down an axiom with a name that looks like one of them.
So no name counts here. A result of compiled code is evaluated once more, and for an answer the solver
remembers the statement that it has proved in this run. -/
namespace Hence.Core.Tactic.Trust
open Lean Meta

private unsafe def evaluated (e : Expr) : MetaM Bool :=
  try withoutModifyingEnv (evalExpr Bool (mkConst ``Bool) e) catch _ => return false

@[implemented_by evaluated] private opaque evaluates (e : Expr) : MetaM Bool

/-- Whether `type` says `e = true` for a closed `e`. With `again` it also has to evaluate to `true` now. -/
def computed (type : Expr) (again : Bool) : MetaM Bool := do
  let (``Eq,#[.const ``Bool [],e,.const ``Bool.true []]) := type.getAppFnArgs | return false
  if e.hasFVar || e.hasMVar || e.hasLevelParam || e.hasLooseBVars then return false
  if again then evaluates e else return true

/-- The axioms of a theorem by their grounds: logic, compiled code and solvers. Any other axiom is an error.
Before a statement is reported, `again` evaluates everything once more. Until then the form is enough. -/
def grounds (root : Name) (again : Bool) : MetaM (List Name × List Name × List Name) := do
  let mut (logic,native,solved) := (([] : List Name),([] : List Name),([] : List Name))
  for a in ← collectAxioms root do
    if [``propext,``Classical.choice,``Quot.sound].contains a then logic := a :: logic
    else if ← Solver.justified a then solved := a :: solved
    else if ← (← getEnv).find? a |>.elim (pure false) (computed ·.type again) then native := a :: native
    else throwError "{root} assumes {a}"
  return (logic.reverse,native.reverse,solved.reverse)

end Hence.Core.Tactic.Trust
