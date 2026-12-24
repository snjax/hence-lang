import Hence.Core.Tactic.Refute
import Hence.Core.Tactic.Condense
import Hence.Core.Tactic.Seal
import Hence.Core.Tactic.Outside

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

private def values (e : Refute.Example) : MetaM MessageData := do
  let list ← e.values.toList.mapM fun (a,n) => return m!"{← ppExpr a} = {Refute.show? n}"
  let note := if e.sampled then m!"\n(a quantified fact was tested on samples only)" else m!""
  return m!"{MessageData.joinSep list ", "}{note}"

/-- Whether a proof of `g` is found. On failure the state is unchanged and nothing says why: a selection
of the facts may well have a counterexample that the others exclude, so none is searched for. `again` as
for `prove`. -/
def closes (g : MVarId) (splits : Nat := 4) (again := true) : MetaM Bool := do
  let saved ← saveState
  let done ← try pure (← prove g splits again).isNone catch e => do
    if e.isInterrupt then throw e
    pure false
  unless done do saved.restore
  return done

/-- Tries to prove `g`. On failure the metavariable context is unchanged. -/
def attempt (g : MVarId) (splits : Nat := 4) : MetaM Outcome := do
  let saved ← saveState
  let result ← try prove g splits catch e => do
    if e.isInterrupt then throw e
    pure (some ⟨g,s!"stopped: {← e.toMessageData.toString}"⟩)
  let some o := result | return .proved
  let find (h : MVarId) : MetaM (Option Refute.Example) := h.withContext do
    let mut hyps := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isProp d.type then hyps := hyps.push (← instantiateMVars d.type)
    Refute.search hyps (← instantiateMVars (← h.getType)) (known := o.reason == falsifiedReason)
  let rest ← o.goal.withContext do
    ppExpr (← instantiateMVars (← o.goal.getType))
  -- The part that stays open can be false even if the whole goal is not executable.
  let part ← find o.goal
  let shown ← part.mapM fun e => o.goal.withContext do values e
  saved.restore
  let (_,h) ← (← mkFreshExprSyntheticOpaqueMVar (← g.getType) |> fun m => g.withContext m).mvarId!.intros
  let example? ← find h
  let condition ← ppGoal h
  match example? with
  | some e =>
    let report := m!"the condition is false for {← h.withContext (values e)}\n{condition}"
    saved.restore
    return .refuted e report
  | none =>
    let why := match shown with
      | some v => m!"This part is false for {v}"
      | none => m!"No counterexample was found"
    let report := m!"no proof ({o.reason}). What remains:\n  {rest}\n{why}\n{condition}"
    saved.restore
    return .stuck report

elab "core_arith" : tactic => Elab.Tactic.withMainContext do
  let g ← Elab.Tactic.getMainGoal
  if ← Optima.direct g (closes · 2) then return ← Elab.Tactic.replaceMainGoal []
  match ← attempt g with
  | .proved => Elab.Tactic.replaceMainGoal []
  | .refuted _ m => throwError "core_arith: {m}"
  | .stuck m => throwError "core_arith: {← Solver.noting m}"

end Hence.Core.Tactic
