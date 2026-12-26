import Hence.Core.Tactic.Solver

/-! What a proof may rest on: the logic of Lean, results of compiled code and answers of a solver.

The last two are axioms, and anybody can write down an axiom with a name that looks like one of them.
So no name counts here. A result of compiled code is evaluated once more, and for an answer the solver
remembers the statement that it has proved in this run. -/
namespace Hence.Core.Tactic.Trust
open Lean Meta

private unsafe def evaluated (e : Expr) : MetaM (Except MessageData Bool) :=
  -- This check comes late, after proofs that may have used up the budget, and has none of its own.
  tryCatchRuntimeEx (.ok <$> withTheReader Core.Context (fun c => {c with maxHeartbeats := 0})
      (withoutModifyingEnv (evalExpr Bool (mkConst ``Bool) e)))
    fun x => return .error x.toMessageData

@[implemented_by evaluated] private opaque evaluates (e : Expr) : MetaM (Except MessageData Bool)

/-- The value of a closed `e`, evaluated now, or why there is none. -/
def again (e : Expr) : MetaM (Except String Bool) := do
  match ← evaluates e with
  | .ok b => return .ok b
  | .error why => return .error (← why.toString)

/-- `e` if `type` says `e = true` for a closed `e`. -/
def computed (type : Expr) : Option Expr := do
  let (``Eq,#[.const ``Bool [],e,.const ``Bool.true []]) := type.getAppFnArgs | none
  guard !(e.hasFVar || e.hasMVar || e.hasLevelParam || e.hasLooseBVars)
  return e

/-- The axioms of these theorems by their grounds: logic, compiled code and solvers. Any other axiom is an error.
Before a statement is reported, `again` evaluates everything once more. Until then the form is enough. -/
def shared (roots : List Name) (again : Bool) : MetaM (List Name × List Name × List Name) := do
  let mut (logic,native,solved) := (([] : List Name),([] : List Name),([] : List Name))
  let mut seen : NameSet := {}
  for root in roots do
    for a in ← collectAxioms root do
      if seen.contains a then continue
      seen := seen.insert a
      if [``propext,``Classical.choice,``Quot.sound].contains a then logic := a :: logic
      else if ← Solver.justified a then solved := a :: solved
      else
        let some e := (← getEnv).find? a |>.bind (computed ·.type) | throwError "{root} assumes {a}"
        if again then
          match ← evaluates e with
          | .ok true => pure ()
          | .ok false => throwError "{root} assumes {a}. This says that the following is true, but it evaluates to false:{indentExpr e}"
          | .error why => throwError "{root} assumes {a}. This says that the following is true, but it cannot be evaluated again, \
              so this proves neither that it is true nor that it is false:{indentExpr e}\nThe reason:{indentD why}"
        native := a :: native
  return (logic.reverse,native.reverse,solved.reverse)

/-- The same for one theorem. -/
def grounds (root : Name) (again : Bool) : MetaM (List Name × List Name × List Name) := shared [root] again

/-- The last two of them, for a report. -/
def json (native solved : List Name) : List (String × Json) :=
  let names := fun (xs : List Name) => Json.arr (xs.map fun n => toJson n.toString).toArray
  [("native",names native),("solvers",names solved)]

end Hence.Core.Tactic.Trust
