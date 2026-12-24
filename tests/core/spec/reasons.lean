import Hence.Core.Certify

/-! The list of reasons to revert as a certificate has it, but without a proof of the code. For untrusted/core_reasons.py,
which puts this in front of a certificate file and ends the file with `unproved_reasons package`. -/

open Lean Meta Elab Command Term Hence.Core Hence.Core.Verify in
/-- Prints for each entry of the package the reasons inside the contract that no proof excludes. -/
elab "unproved_reasons " pkg:ident : command =>
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0, maxRecDepth := 20000}) do
  let root := (← getCurrNamespace) ++ `reasons_
  let s ← Session.open_ root pkg (← realizeGlobalConstNoOverloadWithInfo pkg) []
  -- a certificate defines the methods when it proves their paths
  for ((first,m),i) in s.P.entries.zipIdx do
    let name := if first then `constructor else (`method).appendIndexAfter (i+1)
    discard <| define (root ++ name) (.const ``Spec.Method []) (toExpr m)
  let name := root ++ `explained
  s.explain name
  let some skip := ((← getConstInfo name).type).getAppArgs[1]? | throwError "no list"
  let skip ← unsafe evalExpr (List (List Nat)) (toTypeExpr (List (List Nat))) skip
  let late ← match (← getEnv).find? (name ++ `onTime) with
    | some info => unsafe evalExpr (List (List Nat)) (toTypeExpr (List (List Nat))) info.type.appArg!
    | none => pure skip
  let left := (s.P.entries.zip ((s.P.remaining skip).zip (s.P.remaining late))).map fun ((_,m),(rs,late)) =>
    let text := fun (r : Spec.Revert) => (r.cause.kind,r.condition s.P.spec,r.line)
    toJson [toJson m.canonical,toJson (((rs.filter (·.cause.inner)).map text).eraseDups.map fun r@(kind,condition,line) =>
      toJson [toJson kind,toJson condition,toJson line,toJson !(late.map text).contains r])]
  let moments := if (← getEnv).contains (name ++ `onTime) then s.P.spec.stamps else []
  logInfo m!"reasons {(toJson (moments,Json.arr left.toArray)).compress}"
