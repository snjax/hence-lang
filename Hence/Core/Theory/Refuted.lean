import Hence.Core.Refute.Command

/-! The search for a counterexample to a theorem that scripts/core_theorem.py has found open. -/
namespace Hence.Core.Theory
open Lean Elab Command

/-- The refutation of the theorem `n`. `Audit.lean` finds it by this name, and checks it like every other theorem. -/
def refutedName (n : Name) : Name := `_refuted ++ privateToUserName n

/-- Looks for a history that breaks what these theorems say, and adds a refutation for each one that is false. The message says
for every theorem what has been found. -/
elab "hence_refute " names:str,+ : command => liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  for s in names.getElems do
    let some n := (← getEnv).constants.fold (init := none) fun r n _ => if toString (privateToUserName n) == s.getString then some n else r
      | throwErrorAt s "no theorem {s.getString}"
    let mut row : List (String × Json) := []
    try
      match ← Refute.seek (refutedName n) (← getConstInfo n).type with
      | .refuted _ x ms _ => row := [("counterexample",x.json s.getString),("text",x.text),("milliseconds",ms)]
      | .nothing ms k => row := [("milliseconds",ms),("attempts",k)]
      | .cannot why => row := [("why",← why.toString)]
    catch e => row := [("why",← e.toMessageData.toString)]
    logInfoAt s m!"hence-refuted {(Json.mkObj (("theorem",Json.str s.getString) :: row)).compress}"

end Hence.Core.Theory
