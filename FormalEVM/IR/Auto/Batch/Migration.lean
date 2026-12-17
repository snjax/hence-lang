import FormalEVM.IR.Auto.Batch.Views
import FormalEVM.IR.Auto.WorldTotal

/-! A code switch at a transaction boundary, leaving the entire storage
function unchanged. This module does not assume the new constructor ran. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

variable {α β : Type} {left : α → List Nat} {right : β → List Nat}
    {P : α → Prop} {Q : β → Prop} {extend : α → β}

structure Extension (fromNames toNames : List String)
    (left : α → List Nat) (right : β → List Nat) (P : α → Prop) (Q : β → Prop)
    (extend : α → β) : Prop where
  names : toNames.take fromNames.length = fromNames
  width : ∀ a, (left a).length = fromNames.length ∧
    (right (extend a)).length = toNames.length ∧ (left a).length ≤ modulus
  slots : ∀ a, right (extend a) =
    left a ++ List.replicate (toNames.length - fromNames.length) 0
  preserves : ∀ a, Words left a → P a → Q (extend a)

private theorem pad (xs : List Nat) (n : Nat) :
    overlay (xs ++ List.replicate n 0) (fun _ => 0) = overlay xs (fun _ => 0) := by
  funext i
  unfold overlay
  by_cases inside : i < xs.length
  · rw [List.getElem?_append_left inside]
  · have le := Nat.le_of_not_gt inside
    rw [List.getElem?_append_right le, List.getElem?_eq_none le, List.getElem?_replicate]
    split <;> rfl

variable {fromNames toNames : List String} {a : α} {s : Storage.State}
    {init rt : Bytes} {plan : Plan} {ctor : Constructor β} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint β)} {gs : List (Group β)}

theorem Extension.switch (v : Extension fromNames toNames left right P Q extend)
    (start : Views.ready left P a s) (unused : Exact (left a) s) :
    Views.ready right Q (extend a) s ∧ Exact (right (extend a)) s := by
  have endSlots : Exact (right (extend a)) s := by
    unfold Exact
    rw [v.slots,pad]
    exact unused
  exact ⟨⟨endSlots.fits, start.2.1, v.preserves a
    (start.1.words start.2.1 (v.width a).2.2) start.2.2⟩,endSlots⟩

/-- The precondition is precisely the old lifetime's postcondition.
For every direct history, the new code starts from the same physical slots. -/
def Continue (left : α → List Nat) (right : β → List Nat) (P : α → Prop)
    (Q : β → Prop) (extend : α → β) (code : Bytes) (router : Bucket.Plan)
    (ds : List (Endpoint β)) (gs : List (Group β)) :=
  ∀ {a s} (addr : World.Address) (peers : World.Calls.Ledger Accounts)
      (op : Opening) (calls : List Invocation),
    Views.ready left P a s → Exact (left a) s → World.Calls.precompile addr = false →
    (∀ i ∈ calls, Direct addr i.frame) →
    Views.ready right Q (extend a) s ∧ Exact (right (extend a)) s ∧
    ∃ receipts final b, series calls (Creation.activate addr code s peers op) = some (receipts,final) ∧
      Explains (Online addr code (Views.ready right Q)) (StrictStep router ds gs right)
        calls (Creation.activate addr code s peers op) (extend a) receipts final b ∧
      Online addr code (Views.ready right Q) final b ∧ DSL.Fixed.History ds (extend a) b ∧
      Exact (right b) (project final addr) ∧ final.ledger.state.transient addr 0 = 0

/-- External requests are supported under the code map *after* the switch.
In particular, a call targeting the migrated address must use the new image.
The map is preserved across the entire continuation. -/
def ContinueWithPeers (left : α → List Nat) (right : β → List Nat) (P : α → Prop)
    (Q : β → Prop) (extend : α → β) (code : Bytes) (router : Bucket.Plan)
    (ds : List (Endpoint β)) (gs : List (Group β)) :=
  ∀ {a s} (addr : World.Address) (peers : World.Calls.Ledger Accounts)
      (op : Opening) (calls : List Invocation),
    Views.ready left P a s → Exact (left a) s → World.Calls.precompile addr = false →
    (∀ i ∈ calls, Direct addr i.frame) →
    SupportedSeries addr code (Views.ready right Q) ds gs
      (fun x => if x = addr then code else peers.code x) calls →
    Views.ready right Q (extend a) s ∧ Exact (right (extend a)) s ∧
    ∃ receipts final b, series calls (Creation.activate addr code s peers op) = some (receipts,final) ∧
      final.ledger.code = (fun x => if x = addr then code else peers.code x) ∧
      Explains (Online addr code (Views.ready right Q)) (StrictStep router ds gs right)
        calls (Creation.activate addr code s peers op) (extend a) receipts final b ∧
      Online addr code (Views.ready right Q) final b ∧ DSL.Fixed.History ds (extend a) b ∧
      Exact (right b) (project final addr) ∧ final.ledger.state.transient addr 0 = 0

theorem Extension.resumeWithPeers (v : Extension fromNames toNames left right P Q extend)
    (next : Certified init rt plan ctor right Q router events ds gs (Views.ready right Q)) :
    ContinueWithPeers left right P Q extend rt router ds gs := by
  intro a s addr peers op calls ready exactSlots native direct supported
  obtain ⟨start,slots⟩ := v.switch ready exactSlots
  obtain ⟨image,current⟩ := Creation.activated (addr := addr) (code := rt) (s := s)
    (peers := peers) (opening := op)
  have online : Online addr rt (Views.ready right Q) (Creation.activate addr rt s peers op) (extend a) :=
    ⟨image,next.closed.openTxn start current⟩
  obtain ⟨rs,final,b,ran,steps,post,same⟩ := next.runtime.totalHistory
    next.supplied next.closed online native direct supported
  have changes := projectStrict steps
  exact ⟨start,slots,rs,final,b,ran,same,steps,post,sourceHistory changes,
    Exact.preserved next.width (current.trans slots) rfl direct changes⟩

theorem Extension.resume (v : Extension fromNames toNames left right P Q extend)
    (next : Certified init rt plan ctor right Q router events ds gs (Views.ready right Q))
    (localCode : localOnly gs = true) : Continue left right P Q extend rt router ds gs := by
  intro a s addr peers op calls ready exactSlots native direct
  obtain ⟨start,slots,rs,final,b,ran,_,rest⟩ :=
    v.resumeWithPeers next addr peers op calls ready exactSlots native direct (by
      intro i mem j z ok same free depth d here hit valid allow g group member active
      have h := List.all_eq_true.mp localCode _ group
      simp [active] at h)
  exact ⟨start,slots,rs,final,b,ran,rest⟩

/-- Local typed reverts can use sequence certificates. Prove receipt
    existence from the actual runtime when group modes overapproximate calls. -/
theorem Extension.resumeScanned (v : Extension fromNames toNames left right P Q extend)
    (next : Certified init rt plan ctor right Q router events ds gs (Views.ready right Q))
    (quiet : World.Execution.Coverage.localOnly rt = true) :
    Continue left right P Q extend rt router ds gs := by
  intro a s addr peers op calls ready exactSlots native direct
  obtain ⟨start,slots⟩ := v.switch ready exactSlots
  obtain ⟨image,current⟩ := Creation.activated (addr := addr) (code := rt) (s := s)
    (peers := peers) (opening := op)
  have online : Online addr rt (Views.ready right Q) (Creation.activate addr rt s peers op) (extend a) :=
    ⟨image,next.closed.openTxn start current⟩
  obtain ⟨rs,final,b,ran,steps,post⟩ := next.historyOfReceipts online native direct
    (fun installed ordinary _ _ => World.Execution.Coverage.local_total quiet installed ordinary)
  have changes := projectStrict steps
  exact ⟨start,slots,rs,final,b,ran,steps,post,sourceHistory changes,
    Exact.preserved next.width (current.trans slots) rfl direct changes⟩

end FormalEVM.IR.Auto.Batch.Timed
