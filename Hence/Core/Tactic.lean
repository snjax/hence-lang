import Hence.Core.Tactic.Refute
import Hence.Core.Tactic.Condense
import Hence.Core.Tactic.Seal
import Hence.Core.Tactic.Outside
import Hence.Core.Tactic.Plain
import Hence.Core.Tactic.Products
import Hence.Core.Tactic.Size
import Hence.Core.Tactic.Twins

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

/-- The report of an example, with a mark that leads to its numbers. -/
private def reporting (e : Refute.Example) (report : MessageData) : MetaM MessageData := do
  let store ← Undecided.store
  let n := (← store.get).examples.size
  let lctx ← getLCtx
  store.modify fun f => {f with examples := f.examples.push (lctx,e.values,e.sampled)}
  return .tagged (.num `hence.example n) report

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

/-- What the context says about numbers and other things. -/
private def factsOf (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let mut hyps := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then hyps := hyps.push (← instantiateMVars d.type)
  return hyps

/-- The report about `g` if a short search finds numbers that satisfy all facts and not the goal. A long search
for a proof would be in vain. The state does not change. Without `exact` the facts about all numbers may have been
tested on some of them only: then the report is a strong sign and no more. -/
def refuted? (g : MVarId) (limit : Nat := 20000) (exact := true) : MetaM (Option MessageData) := g.withContext do
  let some e ← Refute.search (← factsOf g) (← instantiateMVars (← g.getType)) (limit := limit) | return none
  unless e.exact || !exact do return none
  return some (← reporting e m!"the condition is false for {← values e}\n{← ppGoal g}")

/-- Tries to prove `g`. On failure the metavariable context is unchanged. -/
def attempt (g : MVarId) (splits : Nat := 4) : MetaM Outcome := do
  let saved ← saveState
  let result ← try prove g splits catch e => do
    if e.isInterrupt then throw e
    pure (some ⟨g,s!"stopped: {← e.toMessageData.toString}"⟩)
  let some o := result | return .proved
  let find (h : MVarId) (near : Array (Expr × Nat) := #[]) : MetaM (Option Refute.Example) := h.withContext do
    Refute.search (← factsOf h) (← instantiateMVars (← h.getType)) (known := o.reason == falsifiedReason) (near := near)
  let rest ← o.goal.withContext do
    ppExpr (← instantiateMVars (← o.goal.getType))
  -- The part that stays open can be false even if the whole goal is not executable.
  let part ← find o.goal
  let shown ← part.mapM fun e => o.goal.withContext do values e
  saved.restore
  let (_,h) ← (← mkFreshExprSyntheticOpaqueMVar (← g.getType) |> fun m => g.withContext m).mvarId!.intros
  let example? ← find h ((part.map (·.values)).getD #[])
  let unreadable ← h.withContext do Refute.unreadable? (← factsOf h) (← instantiateMVars (← h.getType))
  let condition ← ppGoal h
  match example? with
  | some e =>
    let report ← h.withContext do reporting e m!"the condition is false for {← values e}\n{condition}"
    saved.restore
    return .refuted e report
  | none =>
    if shown.isNone then
      saved.restore
      let (_,h) ← g.intros
      if ← Products.closes h then return .proved
      saved.restore
    let why := match shown, unreadable with
      | some v, _ => m!"This part is false for {v}"
      | none, some e => m!"Counterexamples could not be looked for, {e}"
      | none, none => m!"No counterexample was found"
    let report := m!"no proof ({o.reason}). What remains:\n  {rest}\n{why}\n{condition}"
    saved.restore
    return .stuck report

elab "core_arith" : tactic => Elab.Tactic.withMainContext do
  let g ← Elab.Tactic.getMainGoal
  -- `have` leaves a note around the goal that hides its form from the rules
  let g ← match ← instantiateMVars (← g.getType) with
    | t@(.mdata ..) => g.replaceTargetDefEq t.consumeMData
    | _ => pure g
  if ← Optima.direct g (closes · 2) then return ← Elab.Tactic.replaceMainGoal []
  let t ← instantiateMVars (← g.getType)
  if (rel? t ``LE.le <|> rel? t ``LT.lt).isSome then
    if ← plainly g then Elab.Tactic.replaceMainGoal []; return
  let g ← if Optima.width? t then (·.1) <$> Optima.sizes g plainly else pure g
  match ← attempt g with
  | .proved => Elab.Tactic.replaceMainGoal []
  | .refuted _ m => throwError "core_arith: {m}"
  | .stuck m => throwError "core_arith: {← Solver.noting m}"

end Hence.Core.Tactic
