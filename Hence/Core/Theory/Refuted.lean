import Hence.Core.Refute.Unkept
import Hence.Core.Refute.Leap
import Hence.Core.Theory.Curves

/-! The searches that scripts/core_theorem.py starts for the theorems of a user. An open theorem may be false, and the
premises of a proved one may contradict each other. -/
namespace Hence.Core.Theory
open Lean Elab Command

/-- The refutation of the theorem `n`. `Audit.lean` finds it by this name, and checks it like every other theorem. -/
def refutedName (n : Name) : Name := `_refuted ++ privateToUserName n

/-- The theorem that the premises of the theorem `n` are met. -/
def metName (n : Name) : Name := `_met ++ privateToUserName n

/-- Runs a search for each of these theorems, and says what it has found. -/
private def each (names : Array (TSyntax `str)) (search : Name → Expr → MetaM (List (String × Json))) : CommandElabM Unit :=
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    for s in names do
      let some n := (← getEnv).constants.fold (init := none) fun r n _ => if toString (privateToUserName n) == s.getString then some n else r
        | throwErrorAt s "no theorem {s.getString}"
      let row ← try search n (← getConstInfo n).type catch e => pure [("why",Json.str (← e.toMessageData.toString))]
      logInfoAt s m!"hence-searched {(Json.mkObj (("theorem",Json.str s.getString) :: row)).compress}"

/-- Looks for a history that breaks what these theorems say, and adds a refutation for each one that is false. If there is none,
`step` shows a state that keeps the invariants and the statement, and one call after which the statement is false. This tells why an
induction over the calls fails, and does not show that the statement is false. But if a history reaches the state, it is a refutation too. -/
elab "hence_refute " names:str,+ : command => each names.getElems fun n statement => do
  let done (e : Refute.Effort) : List (String × Json) := [("milliseconds",e.ms),("attempts",e.attempts),("effort",e.text)]
  let told (x : Refute.Counterexample) (e : Refute.Effort) := done e ++ [("counterexample",x.json (toString (privateToUserName n))),("needs",x.needs),("contract",x.contract),("text",x.text)]
  match ← Refute.seek (refutedName n) statement with
  | .refuted _ x e => return told x e
  | .nothing e =>
    let step ← try Refute.leap statement 5 catch _ => pure none
    -- If no field had to be changed, these calls are a history, and Lean checks it like every other find.
    if let some x := step then if x.reached then
      let before ← getEnv
      if let some (.refuted _ x e) ← try some <$> Refute.seek (refutedName n) statement (some (.story x.story,e)) x.payments catch _ => pure none then return told x e
      setEnv before
    return done e ++ (step.map fun x => [("step",Json.mkObj [("method",x.method),("reached",x.reached),("text",x.text)])]).getD []
  | .cannot why => return [("why",← why.toString)]

/-- Looks for a history with at least one call that meets the premises of these theorems. -/
elab "hence_meets " names:str,+ : command => each names.getElems fun n statement => do
  match ← Refute.meets statement (metName n) with
  | .ok x => return ("met",x.isSome) :: (x.map fun x => [("contract",Json.str x.contract),("text",Json.str x.text)]).getD []
  | .error why => let why ← why.toString; return [("why",Json.str why),("created",!why.endsWith Refute.noStart)]

/-- Tries to show that these theorems say nothing: that nobody can create the contract, or that no history meets the premises. For those of
which `hence_meets` has found no history. Without an answer nothing is known. -/
elab "hence_empty " names:str,+ : command => each names.getElems fun _ statement => do
  let some a ← Refute.asked? statement | return []
  let shown (e : Expr) : MetaM Bool := do
    try
      let g ← Meta.mkFreshExprSyntheticOpaqueMVar e
      let rest ← Term.TermElabM.run' <| Tactic.run g.mvarId! <| Tactic.evalTactic (← `(tactic| first | (intros; omega) | auto_hence))
      return rest.isEmpty && !(← instantiateMVars g).hasSorry
    catch _ => return false
  if ← shown (.forallE `h a.life (.const ``False []) .default) then return [("empty",Json.str "contracts")]
  if ← shown (← Refute.emptied statement) then return [("empty",Json.str "premises")]
  return []

/-- Looks for calls that break an invariant of these contracts, given as their imported specifications. Theorems about histories are
silent about such calls. A find adds a theorem `Unkept`, and finding nothing does not show that the invariants hold. -/
elab "hence_invariants " specs:term,+ : command =>
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    for s in specs.getElems do
      let e ← instantiateMVars (← Term.elabTermEnsuringType s (Lean.Expr.const ``Core.Spec []))
      let name := `_unkept ++ (e.getAppFn.constName?.getD `contract)
      let done (e : Refute.Effort) : List (String × Json) := [("milliseconds",e.ms),("attempts",e.attempts),("effort",e.text)]
      let row ← try match ← Refute.unkept name e with
          | .refuted _ x e => pure <| done e ++ [("invariant",x.json (toString name)),("text",Json.str x.text)]
          | .nothing e =>
            let limits := if e.requiredRules.isEmpty then [] else
              [("requiredRules",toJson e.requiredRules), ("restriction",Json.str e.scope.trimAscii.toString)]
            pure (done e ++ limits)
          | .cannot why => pure [("why",Json.str (← why.toString))]
        catch e => pure [("why",Json.str (← e.toMessageData.toString))]
      logInfoAt s m!"hence-searched {(Json.mkObj (("contract",Json.str (toString (← Meta.ppExpr e))) :: row)).compress}"

end Hence.Core.Theory
