import Hence.IR.Auto.Batch.MoveForecast
import Hence.IR.Auto.Batch.MoveShortfall

/-! Sufficient input conditions for variable read/write forecasts.
The checked flow determines which callbacks and handlers are admissible.
No execution or forecast is supplied as a premise. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
open DSL.Fixed FrameProof
set_option maxHeartbeats 500000

variable {Scope σ : Type} {peer : ReadPeer Scope} {mix : Mixed peer} {oracle : Oracle peer}

/-- Input checks for one call. A leaf can refuse an operation. Its successful
writes must acknowledge with 1. Reads can produce any one-word answer. -/
inductive Available (_dom : Domain mix) (multi : Bool) (owner : World.Address)
    (oracle : Oracle peer) (q : Request) : Prop where
  | leaf (args : q.method.accepts q.args = true) (addr : q.target = mix.asset.val)
      (mixed : multi = true) (called : q.method ∈ peer.headers)
      (step : ∀ st (v : oracle.valid st), ∃ a, oracle.step owner st q v = some a ∧
        ∀ n, a.val.1.result = .success n → q.method.view = true ∨ n = 1)
  | query (args : q.method.accepts q.args = true) (other : q.target ≠ mix.asset.val)
      (t : World.Address) (addr : q.target = t.val) (mem : mix.peers t)
      (viewing : q.method.view = true) (supported : TokenPeer.supports [q.method] = true)
      (use : ∀ k ∈ readCells q, mix.keys t k) (read : ∀ st, (readValue q st).isSome = true)
  | send (args : q.method.accepts q.args = true) (other : q.target ≠ mix.asset.val)
      (t : World.Address) (addr : q.target = t.val) (mem : mix.peers t)
      (write : q.method.view = false) (use : ∀ k ∈ touched owner q, mix.keys t k)
      (parsed : (Forecast.parseSend q).isSome = true)

/-- Check only reachable continuations. The terminal check works for both
ordinary programs and checked handlers that can signal an unsupported path. -/
def Admits (accept : σ → Bool) (ok : Request → Prop) : Flow (Result σ) → Prop
  | .call q k => ok q ∧ ∀ n : Nat, q.method.view = true ∨ n = 1 →
      Admits accept ok (k (.returned [n]))
  | .done x => accept x.state = true
  | _ => True

def acceptedState (accept : σ → Bool) : Disposition σ → Bool
  | .done x => accept x.state
  | .denied _ => true

abbrev Covered (ok : Request → Prop) : Flow (Result (Option σ)) → Prop :=
  Admits Option.isSome ok

private theorem required {p : Prop} [Decidable p] (h : p) :
    (if ok : p then some (PLift.up ok) else none) = some (PLift.up h) := by simp [h]

private theorem available {α β : Type} {o : Option α} {k : α → Option β}
    {P : β → Prop} {x : α} (hit : o = some x)
    (tail : ∃ a, k x = some a ∧ P a) : ∃ a, o.bind k = some a ∧ P a := by
  rw [hit]
  exact tail

private theorem continued {α β : Type} {o : Option α} {k : α → Option β}
    {P : α → Prop} {Q : β → Prop} (hit : ∃ x, o = some x ∧ P x)
    (tail : ∀ x, P x → ∃ a, k x = some a ∧ Q a) : ∃ a, o.bind k = some a ∧ Q a := by
  obtain ⟨x,ok,h⟩ := hit
  exact available ok (tail x h)

private theorem accepted {q : Request} (h : q.method.accepts q.args = true) :
    (guard (q.method.accepts q.args) : Option Unit) = some () := by simp [guard,h]

/-- Prediction is total on admitted flows, even when a peer declines
a write. The terminal check is preserved on every successful path. -/
theorem predict_admitted (dom : Domain mix) (multi : Bool) (owner : World.Address)
    (s : Snapshot mix oracle) {prog : Flow (Result σ)} {accept : σ → Bool}
    (h : Admits accept (Available dom multi owner oracle) prog) :
    ∃ p, predict dom multi owner s prog = some p ∧ acceptedState accept p.out = true := by
  induction prog generalizing s with
  | fail | reason => exact ⟨_,rfl,rfl⟩
  | done x => exact ⟨_,rfl,h⟩
  | call q k ih =>
    obtain ⟨step,tail⟩ := h
    rw [predict]
    cases step with
    | leaf args addr mixed called step =>
      obtain ⟨⟨a,valid,agree⟩,ok,ack⟩ := step s.ledger s.valid
      apply available (accepted args)
      rw [dite_eq_left addr]
      apply available (required mixed)
      apply available (required called)
      apply available ok
      dsimp only
      split
      · exact ⟨_,rfl,rfl⟩
      next n out =>
        split
        next viewing =>
          apply continued (ih _ _ (tail n (.inl viewing)))
          exact fun _ known => ⟨_,rfl,known⟩
        next notView =>
          apply available (required ((ack n out).resolve_left notView))
          apply continued (ih _ _ (tail 1 (.inr rfl)))
          exact fun _ known => ⟨_,rfl,known⟩
    | query args other t addr mem viewing supported use read =>
      obtain ⟨bound,rfl⟩ : ∃ bound, t = ⟨q.target,bound⟩ := ⟨addr.symm ▸ t.isLt,Fin.ext addr.symm⟩
      let t : World.Address := ⟨q.target,bound⟩
      let _ := dom.listed t
      let _ := dom.keys t
      apply available (accepted args)
      rw [dite_eq_right other]
      apply available (required bound)
      apply available (required mem)
      dsimp only
      rw [dite_eq_left viewing]
      apply available (required supported)
      apply available (required use)
      split
      next miss =>
        have live := read (s.book t)
        rw [miss] at live
        contradiction
      next n _ =>
        apply continued (ih _ _ (tail n (.inl viewing)))
        exact fun _ known => ⟨_,rfl,known⟩
    | send args other t addr mem write use parsed =>
      obtain ⟨bound,rfl⟩ : ∃ bound, t = ⟨q.target,bound⟩ := ⟨addr.symm ▸ t.isLt,Fin.ext addr.symm⟩
      let t : World.Address := ⟨q.target,bound⟩
      let _ := dom.listed t
      let _ := dom.keys t
      apply available (accepted args)
      rw [dite_eq_right other]
      apply available (required bound)
      apply available (required mem)
      dsimp only
      rw [dite_eq_right (Bool.eq_false_iff.mp write)]
      apply available (required use)
      obtain ⟨a,ok⟩ := Option.isSome_iff_exists.mp parsed
      apply available ok
      split
      · apply continued (ih _ _ (tail 1 (.inr rfl)))
        exact fun _ known => ⟨_,rfl,known⟩
      · exact ⟨_,rfl,rfl⟩

/-- Every covered checked flow has a prediction and a decoded disposition.
A denied disposition is a forecast, including when a child declines a write. -/
theorem predict_total (dom : Domain mix) (multi : Bool) (owner : World.Address)
    (s : Snapshot mix oracle) {prog : Flow (Result (Option σ))}
    (h : Covered (Available dom multi owner oracle) prog) :
    ∃ p, predict dom multi owner s prog = some p ∧ (result p.out).isSome = true := by
  obtain ⟨p,found,good⟩ := predict_admitted dom multi owner s h
  refine ⟨p,found,?_⟩
  generalize p.out = out at good ⊢
  match out with
  | .denied _ => rfl
  | .done ⟨none,_,_⟩ => contradiction
  | .done ⟨some _,_,_⟩ => rfl

end Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
