import Hence.Core.Refute.Command

/-! The searches that scripts/core_theorem.py starts for the theorems of a user. An open theorem may be false, and the
premises of a proved one may contradict each other. -/
namespace Hence.Core.Theory
open Lean Elab Command

/-- The refutation of the theorem `n`. `Audit.lean` finds it by this name, and checks it like every other theorem. -/
def refutedName (n : Name) : Name := `_refuted ++ privateToUserName n

/-- Runs a search for each of these theorems, and says what it has found. -/
private def each (names : Array (TSyntax `str)) (search : Name → Expr → MetaM (List (String × Json))) : CommandElabM Unit :=
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    for s in names do
      let some n := (← getEnv).constants.fold (init := none) fun r n _ => if toString (privateToUserName n) == s.getString then some n else r
        | throwErrorAt s "no theorem {s.getString}"
      let row ← try search n (← getConstInfo n).type catch e => pure [("why",Json.str (← e.toMessageData.toString))]
      logInfoAt s m!"hence-searched {(Json.mkObj (("theorem",Json.str s.getString) :: row)).compress}"

/-- Looks for a history that breaks what these theorems say, and adds a refutation for each one that is false. -/
elab "hence_refute " names:str,+ : command => each names.getElems fun n statement => do
  let done (e : Refute.Effort) : List (String × Json) := [("milliseconds",e.ms),("attempts",e.attempts),("effort",e.text)]
  match ← Refute.seek (refutedName n) statement with
  | .refuted _ x e => return done e ++ [("counterexample",x.json (toString (privateToUserName n))),("needs",x.needs),("contract",x.contract),("text",x.text)]
  | .nothing e => return done e
  | .cannot why => return [("why",← why.toString)]

/-- Looks for a history with at least one call that meets the premises of these theorems. -/
elab "hence_meets " names:str,+ : command => each names.getElems fun _ statement => do
  match ← Refute.meets statement with
  | .ok x => return ("met",x.isSome) :: (x.map fun x => [("contract",Json.str x.contract),("text",Json.str x.text)]).getD []
  | .error why => return [("why",← why.toString)]

end Hence.Core.Theory
