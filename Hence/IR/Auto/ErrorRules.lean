import Hence.IR.Auto.ErrorABI
import Lean.Elab.Tactic.ElabTerm
import Hence.IR.Auto.EventReplay
import Hence.IR.Auto.Inference

namespace Hence.IR.Auto.FrameProof
open DSL.Fixed

/-- The event helper hashes a canonical ABI signature, ignoring indexed flags.
    Use its high four bytes only as a hint. Check ErrorDecl.selector with the selected trust profile. -/
private def errorSignature (e : ErrorDecl) : Event := ⟨e.name, e.inputs.map (·, false)⟩

/- Derive typed-error layout and selector facts once, prior to the
    symbolic traversal. Each suggestion is checked with the requested tactic. -/
open Lean Elab Meta Tactic in
def errorRules (es : Expr) (check : TSyntax `tactic) : TacticM (Array (TSyntax `ident)) := do
  let mut rules := #[]
  for decl in (← Inference.elements es) do
    let n := (← Eventful.proposeTag (mkApp (mkConst ``errorSignature) decl)) >>> 224
    let valid := mkIdent (← mkFreshUserName `errorValid)
    let tag := mkIdent (← mkFreshUserName `errorTag)
    let layout := mkIdent (← mkFreshUserName `errorLayout)
    let subject ← Term.exprToSyntax decl
    let inputs ← Term.exprToSyntax (← whnf (mkApp (mkConst ``ErrorDecl.inputs) decl))
    let lit := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| have $valid : ErrorDecl.valid $subject = true := by $check:tactic))
    evalTactic (← `(tactic| have $tag : ErrorDecl.selector $subject = $lit := by $check:tactic))
    evalTactic (← `(tactic| have $layout : ErrorDecl.inputs $subject = $inputs := rfl))
    rules := ((rules.push valid).push tag).push layout
  return rules

end Hence.IR.Auto.FrameProof
