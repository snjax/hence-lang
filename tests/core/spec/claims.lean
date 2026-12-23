import Hence.Core.Spec.Prove
import Hence.Core.Spec.Import

/-! Tries every invariant as a property: is it a consequence of the rest of the source?
`test_claims.py` runs this and compares the results with `claims.json`. -/
open Lean Meta Elab Command Term Hence.Core

private def number : Option Nat → Json
  | some n => .str (toString n)
  | none => .null

/-- One line for the specification, and one for each invariant of it, as a claim about the
    specification without this invariant. -/
elab "claims " file:str : command => liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  match Spec.Import.parseFiles (← Spec.Import.readFiles file.getString) with
  | .error (name,line,why) => logInfo m!"refused {name}: line {line}: {why}"
  | .ok (p,_) =>
    logInfo m!"spec {p.json.compress}"
    for (i,k) in p.invariants.zipIdx do
      let start ← IO.monoMsNow
      let row (status : String) (more : List (String × Json)) := do
        logInfo m!"claim {(Json.mkObj ([("index",toJson k),("line",toJson i.line),("status",.str status),
          ("ms",toJson ((← IO.monoMsNow)-start))] ++ more)).compress}"
      let q := {p with invariants := p.invariants.eraseIdx k}
      try match (← Prove.prove (.mkSimple s!"claim{k}") ⟨"Claim",0,q,[{line := i.line, rule := i.rule}]⟩).1 with
        | .ok _ => row "proved" []
        | .error opens => row "open" [("open",.arr (opens.map fun o => .mkObj [("entry",o.entry),("line",toJson o.line),
            ("example",match o.example? with
              | none => .null
              | some (call,state) => .mkObj [("call",.arr (call.map fun (x,n) => .arr #[x,number n]).toArray),
                  ("state",.arr (state.map fun (x,n,m) => .arr #[x,number n,number m]).toArray)])]))]
      catch e => row "fault" [("why",.str (toString (← e.toMessageData.toString)))]
