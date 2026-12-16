import FormalEVM.DSL.Fixed.Ordered
import FormalEVM.DSL.Fixed.Requests
import FormalEVM.DSL.Fixed.Read
import FormalEVM.IR.Auto.Batch.TokenSends

/-! Check every source endpoint against the same certified runtime. A method
may be excluded from the payment proof only after proving that it makes no
mutable request, including along continuations after unexpected replies. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM DSL.Fixed Coverage FrameProof

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {hs : List Header} {d : Endpoint σ}

abbrev NoSends (d : Endpoint σ) := Uses (fun _ req => req.method.view = true) d

def AllTokenEffects (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (hs : List Header) : Prop :=
  ∀ d ∈ ds, NoSends d ∨
    (Sends.Ordered d ∧ Sends.Claim (fun _ => True) ds d.header.name (Sends.inferred d) ∧
     TokenOutgoing rt router ds groups encode ready d.header.name (Sends.inferred d) hs)

def Classified (ds : List (Endpoint σ)) (groups : List (Group σ)) (d : Endpoint σ) :=
  NoSends d ∨ (Calls.covered ds groups d.header.name = true ∧
    ds.filter (fun e => e.header.name == d.header.name) = [d] ∧ Sends.Ordered d)

/-- Inferred requests depend on the entry state, context and arguments.
Unstored post-state values cannot affect the predicted transcript. -/
theorem Certified.inferredTokenEffects
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (effects : TokenPeer.Effects hs Token.code)
    (checked : ∀ d ∈ ds, Classified ds groups d) :
    AllTokenEffects rt router ds groups encode ready hs := by
  intro d mem
  rcases checked d mem with silent | ⟨selected,unique,ordered⟩
  · exact .inl silent
  · have claim := ordered.claim unique
    have sends := certified.outgoingCongr claim (fun _ _ _ => trivial) selected
      (fun _ _ _ _ _ _ => rfl)
    exact .inr ⟨ordered,claim,sends.tokens effects⟩

theorem Certified.allTokenEffects
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (effects : TokenPeer.Effects hs Token.code)
    (inj : ∀ x y, encode x = encode y → x = y)
    (checked : ∀ d ∈ ds, Classified ds groups d) :
    AllTokenEffects rt router ds groups encode ready hs := by
  let _ := inj
  exact certified.inferredTokenEffects effects checked

private def Each {α : Type} (P : α → Prop) (xs : List α) : Prop := ∀ y ∈ xs, P y

private theorem byRows {α : Type} {P : α → Prop} {xs : List α}
    (safe : Each P xs) : ∀ y ∈ xs, P y := safe

private theorem eachCons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (head : P x) (tail : Each P xs) : Each P (x :: xs) := by
  intro y h
  rcases List.mem_cons.mp h with rfl | h
  · exact head
  · exact tail y h

private theorem eachNil {α : Type} {P : α → Prop} : Each P ([] : List α) := by simp [Each]

macro "verify_token_actions " table:ident : tactic =>
  `(tactic| (
    unfold $table:ident
    apply byRows
    repeat' with_reducible apply eachCons
    all_goals first
      | exact eachNil
      | (refine Or.inr ⟨rfl, rfl, ?_⟩; verify_ordered_action)
      | (apply Or.inl
         first | refine Uses.query ?_ | refine Uses.action ?_ | refine Uses.ackAction ?_
         intro s c
         check_requests [readWord, transfer, transferFrom, send, unchanged])))

end FormalEVM.IR.Auto.Batch.Timed
