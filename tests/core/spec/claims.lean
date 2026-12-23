import Hence.Core.Spec.Prove
import Hence.Core.Spec.Import

/-! Tries every invariant as a property: is it a consequence of the rest of the source?
`test_claims.py` runs this and compares the results with `claims.json`. -/
open Lean Meta Elab Command Term Hence.Core

private def number : Option Nat → Json
  | some n => .str (toString n)
  | none => .null

private def readSource (file : TSyntax `str) (use : Hence.Core.Spec → TermElabM Unit) : CommandElabM Unit :=
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    match Spec.Import.parseFiles (← Spec.Import.readFiles file.getString) with
    | .error (name,line,why) => logInfo m!"refused {name}: line {line}: {why}"
    | .ok (p,_) => use p

elab "read " file:str : command => readSource file fun p => logInfo m!"spec {p.json.compress}"

/-- Tries one invariant, counted from 0, as a claim about the specification without it. -/
elab "claim " file:str k:num : command => readSource file fun p => do
  let some i := p.invariants[k.getNat]? | logInfo "refused: no such rule"
  let start ← IO.monoMsNow
  let row (status : String) (more : List (String × Json)) := do
    logInfo m!"claim {(Json.mkObj ([("status",.str status),("ms",toJson ((← IO.monoMsNow)-start))] ++ more)).compress}"
  let q := {p with invariants := p.invariants.eraseIdx k.getNat}
  try match (← Prove.prove `claim ⟨"Claim",0,q,[{line := i.line, rule := i.rule}]⟩).1 with
    | .ok _ => row "proved" []
    | .error opens => row "open" [("open",.arr (opens.map fun o => .mkObj [("entry",o.entry),("line",toJson o.line),
        ("example",match o.example? with
          | none => .null
          | some (call,state) => .mkObj [("call",.arr (call.map fun (x,n) => .arr #[x,number n]).toArray),
              ("state",.arr (state.map fun (x,n,m) => .arr #[x,number n,number m]).toArray)])]))]
  catch e => row "fault" [("why",.str (toString (← e.toMessageData.toString)))]
