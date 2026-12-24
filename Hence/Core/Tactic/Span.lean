import Hence.Core.Tactic.Parts

/-!
The invariant of a search says where the interval lies and what holds at its ends. The second part has the
constraint of the solver with all its coefficients, and everything that a path has computed is behind them.
The first part is about two numbers. It becomes facts of its own, which a search for a proof reads without the
coefficients: the value at which the next loop starts is bounded by them alone.
-/
namespace Hence.Core.Tactic
open Lean Meta

def spans (goal : MVarId) : MetaM MVarId := do
  let mut g := goal
  for d in ← goal.withContext getLCtx do
    if d.isImplementationDetail then continue
    let p ← goal.withContext <| instantiateMVars d.type
    let some rules := [(``Math.Octave.Inv,[``Math.Octave.order,``Math.Octave.last]),
        (``Math.Halving.Inv,[``Math.Halving.order,``Math.Halving.last])].findSome? fun (inv,rules) =>
      if p.isAppOfArity inv 4 then some rules else none | continue
    for rule in rules do
      g ← g.withContext do
        let h ← mkAppM rule #[d.toExpr]
        let t ← instantiateMVars (← inferType h)
        if !t.hasFVar || (← withReducible <| findLocalDeclWithType? t).isSome then return g
        return (← haveFact g `span t h).2
  return g

end Hence.Core.Tactic
