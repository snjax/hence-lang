import FormalEVM.IR.Auto.InferUpdates

/-! Select replay candidates by the declarations referenced in the source
body, independently of public names, selectors and declaration positions.
This is a syntactic hint only. No unfolding, and no inference of semantic
equivalence from a match. Replay and coverage check the original endpoints. -/
namespace FormalEVM.IR.Auto.Inference
open Lean Meta Elab DSL.Fixed

private def rows (ds enc : Term) (view : Bool) (yes no : Array Name) :
    Term.TermElabM Expr :=
  Update.withSelection ds enc none fun _ _ _ _ methods => do
    let mut found := #[]
    for d in methods, i in [:methods.size] do
      let d := d.consumeMData
      let isQuery := d.isAppOfArity ``query 5
      unless isQuery || d.isAppOfArity ``action 4 || d.isAppOfArity ``ackAction 4 do
        throwError "expected a Fixed method at index {i}"
      if isQuery != view then continue
      let refers := fun n => (d.appArg!.find? (·.isConstOf n)).isSome
      if yes.all refers && !no.any refers then found := found.push i
    return toExpr found.toList

elab "infer_rows " ds:term " using " enc:term " views_with "
    "[" yes:ident,* "]" " without_refs " "[" no:ident,* "]" : term => do
  rows ds enc true (← yes.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n)
    (← no.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n)

elab "infer_rows " ds:term " using " enc:term " actions_with "
    "[" yes:ident,* "]" " without_refs " "[" no:ident,* "]" : term => do
  rows ds enc false (← yes.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n)
    (← no.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n)

end FormalEVM.IR.Auto.Inference
