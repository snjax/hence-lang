import Lean.Elab.Tactic.ElabTerm
import FormalEVM.IR.Auto.Inference
import FormalEVM.IR.Auto.EventReplay
import FormalEVM.IR.Auto.OffsetGuard
import FormalEVM.IR.Checked.Dispatch

/-! A closed table for contracts composed of local Fixed updates. The
statement only depends on actual code, router, public endpoints, events
and the state representation. It never mentions the inferred plans. -/
namespace FormalEVM.IR.Auto.Update
open EVM DSL.Fixed FrameProof

variable {σ : Type}

def Verified (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat)
    (events : List Event) (ds : List (Endpoint σ)) : Prop :=
  (∃ rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows) ∧
  ∀ d ∈ ds, WidthGuard.Linked c p (Fits encode) (Eventful.Agrees events encode) d

variable {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {ds : List (Endpoint σ)} {labels tags : List Nat}
    {encode : σ → List Nat} {events : List Event}

/-- For a mixed table only the selected rows have this update semantics. -/
theorem certifySelected
    (indices : List Nat) (ts : List WidthGuard.Trace)
    (entry : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (paths : verifyWith WidthGuard.check c p labels
      (pick ds indices) (pick tags indices) ts = true)
    (model : obligations (WidthGuard.Implements (Fits encode) (Eventful.Agrees events encode))
      (pick ds indices) ts) :
    (pick ds indices).length = indices.length ∧
    ∀ d ∈ pick ds indices, WidthGuard.Linked c p (Fits encode) (Eventful.Agrees events encode) d :=
  certifyWith WidthGuard.check
    (P := WidthGuard.Implements (Fits encode) (Eventful.Agrees events encode))
    (Q := WidthGuard.Linked c p (Fits encode) (Eventful.Agrees events encode))
    entry scan wire count paths model (fun h m s id ok imp => WidthGuard.link h m s id ok imp)

theorem certify
    (indices : List Nat) (ts : List WidthGuard.Trace)
    (entry : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (complete : pick ds indices = ds)
    (count : (pick ds indices).length = indices.length)
    (paths : verifyWith WidthGuard.check c p labels
      (pick ds indices) (pick tags indices) ts = true)
    (model : obligations (WidthGuard.Implements (Fits encode) (Eventful.Agrees events encode))
      (pick ds indices) ts) : Verified c p encode events ds := by
  have verified := certifySelected indices ts entry scan wire count paths model
  rw [complete] at verified
  exact ⟨⟨rows,entry⟩,verified.2⟩

/- Compute each declared topic once. Discharge the numeric equalities in
the kernel before symbolic replay, so a mismatched PUSH32 is a simple
constant comparison even on the rejection path of the prover. -/
open Lean Elab Meta Tactic in
elab "replay_updates " store:ident " with " events:term : tactic => withMainContext do
  let es ← elabTerm events none
  let mut rules := #[store]
  for event in (← Inference.elements es) do
    let app := mkApp (mkConst ``Eventful.tag) event
    let .ok value := Kernel.whnf (← getEnv) (← getLCtx) app | throwError "expected a closed event signature"
    let some n ← getNatValue? value | throwError "expected a constant signature topic, got {value}"
    let key := mkIdent (← mkFreshUserName `eventTag)
    let subject ← Term.exprToSyntax event
    let lit := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| have $key : Eventful.tag $subject = $lit := by decide +kernel))
    rules := rules.push key
  evalTactic (← `(tactic| replay_guarded [$[$rules:ident],*]))

end FormalEVM.IR.Auto.Update
