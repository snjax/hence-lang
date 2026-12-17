import FormalEVM.IR.Auto.Remote.Sequence.EventReplay

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open DSL.Fixed

/-- The event helper hashes a canonical ABI signature, ignoring indexed flags.
    Use its high four bytes only as a hint. The kernel checks ErrorDecl.selector. -/
private def errorSignature (e : ErrorDecl) : Event := ⟨e.name, e.inputs.map (·, false)⟩

/- Specialize the declared errors once per replay. The symbolic branch must
    still establish argument bounds and the exact slice returned by REVERT. -/
syntax "replay_sequence_errors " ident (&"withEvents" ident)? (&"narrow")? "[" ident,* "]" : tactic

open Lean Elab Meta Tactic in
elab_rules : tactic
| `(tactic| replay_sequence_errors $errors:ident $[withEvents $events:ident]? $[narrow%$narrow]?
    [$extra:ident,*]) => withMainContext do
  let es ← elabTerm errors none
  let mut rules := extra.getElems
  for decl in (← Inference.elements es) do
    let n := (← Eventful.proposeTag (mkApp (mkConst ``errorSignature) decl)) >>> 224
    let valid := mkIdent (← mkFreshUserName `errorValid)
    let tag := mkIdent (← mkFreshUserName `errorTag)
    let layout := mkIdent (← mkFreshUserName `errorLayout)
    let subject ← Term.exprToSyntax decl
    let inputs ← Term.exprToSyntax (← whnf (mkApp (mkConst ``ErrorDecl.inputs) decl))
    let lit := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| have $valid : ErrorDecl.valid $subject = true := by decide +kernel))
    evalTactic (← `(tactic| have $tag : ErrorDecl.selector $subject = $lit := by decide +kernel))
    evalTactic (← `(tactic| have $layout : ErrorDecl.inputs $subject = $inputs := rfl))
    rules := ((rules.push valid).push tag).push layout
  if let some ev := events then
    evalTactic (← `(tactic| replay_sequence_events $ev:ident $[narrow%$narrow]? [$[$rules:ident],*,
      DSL.Fixed.requireOr, ErrorDecl.accepts, reasonData, Reason.encode]))
  else if narrow.isSome then
    evalTactic (← `(tactic| replay_sequence_inputs [$[$rules:ident],*, DSL.Fixed.requireOr,
      ErrorDecl.accepts, reasonData, Reason.encode, continueStep]))
  else
    evalTactic (← `(tactic| replay_sequence_math [$[$rules:ident],*] model
      [DSL.Fixed.requireOr, ErrorDecl.accepts, reasonData, Reason.encode]))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
