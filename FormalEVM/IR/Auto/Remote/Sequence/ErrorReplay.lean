import FormalEVM.IR.Auto.Remote.Sequence.EventReplay
import FormalEVM.DSL.Fixed.Normalize

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed

/-- The event helper hashes a canonical ABI signature, ignoring indexed flags.
    Use its high four bytes only as a hint. Check ErrorDecl.selector with the selected trust profile. -/
private def errorSignature (e : ErrorDecl) : Event := ⟨e.name, e.inputs.map (·, false)⟩

/-- Keep the dependent branch opaque until the rejecting machine edge is
    known. The guard may constrain an otherwise unrestricted ABI word. -/
def onDenial (decl : ErrorDecl) (values : List Nat) : DSL.Fixed.Flow Unit :=
  if h : decl.accepts values then .reason (.custom decl values h) else .fail

theorem separateDenial (p : Prop) [Decidable p] (decl : ErrorDecl) (values : List Nat) :
    requireOr p decl values = if p then .done () else onDenial decl values := rfl

/-- A typed REVERT requires both a canonical ABI tuple on this branch and
    the exact error bytes. Never coerce an out-of-range value into the tuple. -/
theorem checkDenial {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {off len : Nat}
    {xs ws : List Nat} {s : Storage.State} {decl : ErrorDecl} {values : List Nat}
    {k : Unit → DSL.Fixed.Flow (Result σ)} :
    Trace.eval data i e clock logs Q .reason (off::len::xs) s ws ((onDenial decl values).bind k) ↔
      decl.accepts values = true ∧ off+len ≤ 32*ws.length ∧
      EVM.slice (payload ws) off len = EVM.write 4 decl.selector ++ values.flatMap (EVM.write 32) := by
  unfold onDenial
  split <;> simp [*, Trace.eval, DSL.Fixed.Flow.bind, reasonData, Reason.encode]

/- Specialize the declared errors once per replay. The symbolic branch must
    still establish argument bounds and the exact slice returned by REVERT. -/
syntax "replay_sequence_errors " ident (&"withEvents" ident)? (&"narrow")?
    (&"nativeHashes")? "[" ident,* "]" : tactic

open Lean Elab Meta Tactic in
elab_rules : tactic
| `(tactic| replay_sequence_errors $errors:ident $[withEvents $events:ident]? $[narrow%$narrow]?
    $[nativeHashes%$fast]? [$extra:ident,*]) => withMainContext do
  let es ← elabTerm errors none
  let check ← if fast.isSome then `(tactic| native_decide) else `(tactic| decide +kernel)
  -- An acknowledgement wraps the action in another bind. Expose the
  -- failing guard even when a success continuation packages the result.
  let mut rules := extra.getElems.push (mkIdent ``DSL.Fixed.Normalize.bindAssoc)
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
  if let some ev := events then
    evalTactic (← `(tactic| replay_sequence_events $ev:ident $[narrow%$narrow]? $[nativeHashes%$fast]?
      [$[$rules:ident],*,
      separateDenial, checkDenial, reasonData, Reason.encode]))
  else if narrow.isSome then
    evalTactic (← `(tactic| replay_sequence_inputs [$[$rules:ident],*, separateDenial, checkDenial,
      reasonData, Reason.encode, continueStep]))
  else
    evalTactic (← `(tactic| replay_sequence_math [$[$rules:ident],*] model
      [separateDenial, checkDenial, reasonData, Reason.encode]))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
