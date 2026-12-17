import Lean.Elab.Tactic.ElabTerm
import FormalEVM.IR.Auto.EventReplay
import FormalEVM.IR.Auto.Inference
import FormalEVM.IR.Auto.Remote.Sequence.Replay

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed

/- Specialize signatures and indexed layouts once, before symbolic execution.
Even an event with only topics has an obligation about its empty data field. -/
open Lean Elab Meta Tactic in
elab "replay_sequence_events " events:ident narrow:(&"narrow")?
    fast:(&"nativeHashes")? "[" extra:ident,* "]" : tactic =>
    withMainContext do
  let es ← elabTerm events none
  let check ← if fast.isSome then `(tactic| native_decide) else `(tactic| decide +kernel)
  let mut rules := extra.getElems
  for event in (← Inference.elements es) do
    let n ← Eventful.proposeTag event
    let topic := mkIdent (← mkFreshUserName `eventTopic)
    let layout := mkIdent (← mkFreshUserName `eventLayout)
    let subject ← Term.exprToSyntax event
    let inputs ← Term.exprToSyntax (← whnf (mkApp (mkConst ``Event.inputs) event))
    let lit := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| have $topic : Eventful.tag $subject = $lit := by $check:tactic))
    evalTactic (← `(tactic| have $layout : Event.inputs $subject = $inputs := rfl))
    rules := (rules.push topic).push layout
  if narrow.isSome then
    evalTactic (← `(tactic| replay_sequence_inputs [$[$rules:ident],*, continueStep]))
  else
    evalTactic (← `(tactic| replay_sequence_math [$[$rules:ident],*] model []))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
