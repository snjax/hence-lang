import Lean.Elab.Tactic.ElabTerm
import FormalEVM.IR.Auto.Inference
import FormalEVM.IR.Auto.EventReplay
import FormalEVM.IR.Auto.ProjectionWidths
import FormalEVM.DSL.Fixed.Normalize
import FormalEVM.IR.Auto.OffsetGuard
import FormalEVM.IR.Checked.Dispatch

/-! A closed table for contracts composed of local Fixed updates. The
statement only depends on actual code, router, public endpoints, events
and the state representation. It never mentions the inferred plans. -/
namespace FormalEVM.IR.Auto.Update
open EVM DSL.Fixed FrameProof

variable {σ : Type}

def VerifiedAt (pre : σ → Storage.State → Prop) (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat)
    (events : List Event) (ds : List (Endpoint σ)) : Prop :=
  (∃ rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows) ∧
  ∀ d ∈ ds, WidthGuard.Linked c p pre (Eventful.Agrees events encode) d

abbrev Verified (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat)
    (events : List Event) (ds : List (Endpoint σ)) :=
  VerifiedAt (Fits encode) c p encode events ds

variable {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {ds : List (Endpoint σ)} {labels tags : List Nat}
    {encode : σ → List Nat} {events : List Event}

/-- For a mixed table only the selected rows have this update semantics. -/
theorem certifySelected
    {pre : σ → Storage.State → Prop}
    (indices : List Nat) (ts : List WidthGuard.Trace)
    (entry : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (paths : verifyWith WidthGuard.check c p labels
      (pick ds indices) (pick tags indices) ts = true)
    (model : obligations (WidthGuard.Implements pre (Eventful.Agrees events encode))
      (pick ds indices) ts) :
    (pick ds indices).length = indices.length ∧
    ∀ d ∈ pick ds indices, WidthGuard.Linked c p pre (Eventful.Agrees events encode) d :=
  certifyWith WidthGuard.check
    (P := WidthGuard.Implements pre (Eventful.Agrees events encode))
    (Q := WidthGuard.Linked c p pre (Eventful.Agrees events encode))
    entry scan wire count paths model (fun h m s id ok imp => WidthGuard.link h m s id ok imp)

theorem certify
    {pre : σ → Storage.State → Prop}
    (indices : List Nat) (ts : List WidthGuard.Trace)
    (entry : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (complete : pick ds indices = ds)
    (count : (pick ds indices).length = indices.length)
    (paths : verifyWith WidthGuard.check c p labels
      (pick ds indices) (pick tags indices) ts = true)
    (model : obligations (WidthGuard.Implements pre (Eventful.Agrees events encode))
      (pick ds indices) ts) : VerifiedAt pre c p encode events ds := by
  have verified := certifySelected indices ts entry scan wire count paths model
  rw [complete] at verified
  exact ⟨⟨rows,entry⟩,verified.2⟩

/-- Checked operations remain symbolic. The arithmetic decoder supplies
the same Option equations that the source computation binds, so even an
unused overflowing result must roll back the whole action. -/
macro "replay_ready_with" "[" rules:ident,* "]" "(" reduce:ident "," expected:ident ")"
    " finish " w:ident f:ident " => " close:tacticSeq :
    tactic => `(tactic|
  (repeat
    apply addWrite
    · factor_words
      constructor
      · check_widths [ackAction]
      intro j $f:ident a s ready input
      obtain ⟨fits, bounds⟩ := ready
      have senderWidth := ($f:ident).sender.isLt
      apply $reduce:ident input
      intro $w:ident accepted
      unfold $expected:ident Endpoint.admit
      simp only [accepted,↓reduceIte]
      rw [expand fits]
      simp [action,ackAction,Header.accepts,Header.layout,Field.layout,
        arguments,DSL.Fixed.accepts,Atom.accepts,List.range_succ] at accepted
      simp [FrameProof.Words, Surface.Narrow, Surface.scalar, Surface.array,
        Atom.accepts, EVM.modulus, -List.mem_range, List.range_succ, $[$rules:ident],*] at bounds
      -- Expose the sender's word bound before contextual simplification
      -- for address-backed updates with a checked debit.
      try have senderFits := bounds.1.2 _ senderWidth
      as_aux_lemma =>
        normalize_events [Field.decode, Atom.decode, List.range_succ,
          Arithmetic.eval, DSL.Checked.Bin.eval, Normalize.liftNone, Normalize.liftSome,
          timeBound, guardThenFail, arguments, accepted, $[$rules:ident],*]
        ($close:tacticSeq)
   exact True.intro))

macro "replay_ready" "[" rules:ident,* "]" : tactic =>
  `(tactic| replay_ready_with [$[$rules:ident],*] (symbolic, expectation) finish w f => finish_events)

/- Compute each declared topic once. Discharge the numeric equalities in
the kernel before symbolic replay, so a mismatched PUSH32 is a simple
constant comparison even on the rejection path of the prover. -/
open Lean Elab Meta Tactic in
def eventRules (es : Expr) : TacticM (Array Ident) := do
  let mut rules := #[]
  for event in (← Inference.elements es) do
    let n ← Eventful.proposeTag event
    let key := mkIdent (← mkFreshUserName `eventTag)
    let subject ← Term.exprToSyntax event
    let lit := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| have $key : Eventful.tag $subject = $lit := by decide +kernel))
    rules := rules.push key
  return rules

open Lean Elab Meta Tactic in
elab "replay_updates " store:ident " with " events:term " using " "[" extra:ident,* "]" : tactic => withMainContext do
  let es ← elabTerm events none
  let rules := #[store] ++ (← eventRules es) ++ extra.getElems
  let goal ← instantiateMVars (← getMainTarget)
  if (goal.find? (·.isAppOfArity ``Eventful.Ready 3)).isSome then
    evalTactic (← `(tactic| replay_ready [$[$rules:ident],*]))
  else
    evalTactic (← `(tactic| replay_guarded [$[$rules:ident],*]))

macro "replay_updates " store:ident " with " events:term : tactic =>
  `(tactic| replay_updates $store with $events using [])

end FormalEVM.IR.Auto.Update
