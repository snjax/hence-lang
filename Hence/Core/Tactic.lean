import Hence.Core.Tactic.Refute

/-!
`core_arith` closes conditions over words from the local context. An open condition is reported
with the smallest counterexample found, or with the part that no rule closes.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- The result for one condition. -/
inductive Outcome where
  | proved
  /-- False for these values of the unknowns. -/
  | refuted (example? : Refute.Example) (report : MessageData)
  /-- Neither a proof nor a counterexample. -/
  | stuck (report : MessageData)

/-- Tries to prove `g`. On failure the metavariable context is unchanged. -/
def attempt (g : MVarId) (splits : Nat := 4) : MetaM Outcome := do
  let saved ← saveState
  let result ← try prove g splits catch e => do
    if e.isInterrupt then throw e
    pure (some ⟨g,s!"stopped: {← e.toMessageData.toString}"⟩)
  let some o := result | return .proved
  let rest ← o.goal.withContext do
    ppExpr (← instantiateMVars (← o.goal.getType))
  saved.restore
  let (_,h) ← (← mkFreshExprSyntheticOpaqueMVar (← g.getType) |> fun m => g.withContext m).mvarId!.intros
  let example? ← h.withContext do
    let mut hyps := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isProp d.type then hyps := hyps.push (← instantiateMVars d.type)
    Refute.search hyps (← instantiateMVars (← h.getType))
  let condition ← ppGoal h
  match example? with
  | some e =>
    let values ← h.withContext <| e.values.toList.mapM fun (a,n) =>
      return m!"{← ppExpr a} = {Refute.show? n}"
    let note := if e.sampled then m!"\n(a quantified fact was tested on samples only)" else m!""
    let report := m!"the condition is false for {MessageData.joinSep values ", "}{note}\n{condition}"
    saved.restore
    return .refuted e report
  | none =>
    let report := m!"no proof and no counterexample ({o.reason}). What remains:\n  {rest}\nof\n{condition}"
    saved.restore
    return .stuck report

elab "core_arith" : tactic => Elab.Tactic.withMainContext do
  let g ← Elab.Tactic.getMainGoal
  match ← attempt g with
  | .proved => Elab.Tactic.replaceMainGoal []
  | .refuted _ m => throwError "core_arith: {m}"
  | .stuck m => throwError "core_arith: {m}"

end Hence.Core.Tactic
