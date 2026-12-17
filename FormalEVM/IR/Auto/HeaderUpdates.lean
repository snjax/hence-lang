import FormalEVM.IR.Auto.EventfulHeader
import FormalEVM.IR.Auto.UpdateReplay

namespace FormalEVM.IR.Auto.Update
open EVM DSL.Fixed FrameProof

variable {guarded : Bool} {σ : Type} {events : List Event} {encode : σ → List Nat}

/-- The decoded word stream remains symbolic while evaluating a method.
    Both its source-level reply and the EVM suffix follow the same header. -/
def replyResult (ack : Bool) (events : List Event) (encode : σ → List Nat)
    (self : Nat) (s t : Storage.State) : DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop
  | .done r => r.values = (if ack then [1] else []) ∧ r.logs.all (Eventful.legal events) = true ∧
    t.logs = s.logs ++ r.logs.map (Eventful.encodeLog self) ∧
    t.current = overlay (encode r.state) s.current
  | _ => False

def replyExpectation (events : List Event) (encode : σ → List Nat)
    (d : Endpoint σ) (a : σ) (ctx : Context) (word : Nat → Nat) (s : Storage.State) : LocalPost :=
  fun rev t =>
    let out := d.admit a ctx (arguments d.header word)
    if rev then t = s ∧ out = .fail
    else replyResult (WidthGuard.acknowledges d.header) events encode ctx.self s t out

theorem symbolicReply {d : Endpoint σ} {a : σ} {ctx : Context} {i : Input} {s : Storage.State}
    {e : Storage.Env} {time : Nat} {flow : FrameProof.Flow}
    (valid : WidthGuard.accepted d.header i = true)
    (step : ∀ w : Nat → Nat, d.header.accepts (arguments d.header w) = true →
      flow.eval w i e time s (replyExpectation events encode d a ctx w s) [] s) :
    flow.eval (WP.words i) i e time s (Eventful.WithReply events encode d a ctx i s) [] s := by
  have eq : Eventful.WithReply events encode d a ctx i s =
      replyExpectation events encode d a ctx (WP.words i) s := by
    funext rev t
    cases rev
    · apply propext
      simp only [Eventful.WithReply,Eventful.WithAck,replyExpectation,Bool.false_eq_true,↓reduceIte]
      rw [show Surface.params d.header i = arguments d.header (WP.words i) from rfl]
      cases d.admit a ctx (arguments d.header (WP.words i)) with
      | done r => cases r; simp [replyResult, and_assoc]
      | _ => simp [replyResult]
    · rfl
  rw [eq]
  exact step _ valid

theorem certifySelectedHeaders
    {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {ds : List (Endpoint σ)} {labels tags : List Nat}
    {pre : σ → Storage.State → Prop}
    (indices : List Nat) (ts : List WidthGuard.Trace)
    (entry : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (paths : verifyHeaders (WidthGuard.checkHeaderAt guarded) c p labels (pick ds indices) (pick tags indices) ts = true)
    (model : obligations (WidthGuard.Implements pre (Eventful.WithReply events encode))
      (pick ds indices) ts) :
    (pick ds indices).length = indices.length ∧
    ∀ d ∈ pick ds indices, WidthGuard.LinkedHeader c p pre (Eventful.WithReply events encode) d guarded :=
  certifyHeaders (WidthGuard.checkHeaderAt guarded)
    (P := WidthGuard.Implements pre (Eventful.WithReply events encode))
    (Q := fun d => WidthGuard.LinkedHeader c p pre (Eventful.WithReply events encode) d guarded)
    entry scan wire count paths model (fun h m s id ok imp => WidthGuard.linkHeader h m s id ok imp)

/- Check void and acknowledged scalar updates together. The header selects
    the expected reply independently of the lifted success path. -/
open Lean Elab Meta Tactic in
elab "replay_header_updates " store:ident " with " events:ident " using " "[" extra:ident,* "]" :
    tactic => withMainContext do
  let es ← elabTerm events none
  let rules := #[store, events] ++ (← eventRules es) ++ extra.getElems
  evalTactic (← `(tactic|
    replay_ready_with [$[$rules:ident],*, ackAction, WidthGuard.acknowledges, replyResult]
      (symbolicReply, replyExpectation) finish w f => finish_events))

end FormalEVM.IR.Auto.Update
