import Hence.Core.Sound.Still

/-! The ether of a call has arrived when the called code starts: it is part of
the balance of the account. That holds for every frame that acts for another
account than its caller. Code that runs for the account of the caller keeps the
value of the caller, who may have spent it. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

variable {p q : Process} {t : Call} {j : State} {f : Frame}

/-- The value of the frame is part of the balance of its account. -/
def Paid (j : State) (f : Frame) : Prop := f.value ≤ j.ledger.balance f.owner

/-- After a transfer the receiver has at least what was sent, also if the sender is the receiver. -/
theorem transfer_paid {S : Type} (l : Ledger S) {src dst : Address} {v : Nat} (funds : v ≤ l.balance src) :
    v ≤ (l.transfer src dst v).balance dst := by
  unfold Ledger.transfer
  split
  · next h =>
    rcases h with zero | same
    · omega
    · exact same ▸ funds
  · next h =>
    have ne : dst ≠ src := fun e => h (.inr e.symm)
    dsimp only
    rw [ite_eq_right ne,ite_eq_left rfl]
    omega

/-- A call pays the frame that it starts, unless this frame acts for the account of the caller with
the value of the caller. -/
theorem enter_paid (act : step p = .enter t) :
    Paid t.entry t.child ∨
      t.msg.kind = .delegateCall ∧ t.child.owner = p.env.owner ∧ t.child.value = p.env.value := by
  have e := entered (entered_step act)
  have funds : t.msg.transfer ≤ t.suspended.journal.ledger.balance t.suspended.env.owner := by
    rw [e.owner,e.touch]; exact e.funds
  have arrived := transfer_paid t.suspended.journal.ledger (dst := t.msg.target) funds
  have go := e.dispatch
  unfold Paid Ticket.entry
  dsimp only
  unfold Message.transfer at arrived ⊢
  cases kind : t.msg.kind <;> rw [kind] at go arrived <;> unfold Frame.child at go <;> dsimp only at go arrived ⊢
  · split at go
    · contradiction
    · rw [← Option.some.inj go]; exact .inl arrived
  · rw [← Option.some.inj go]; exact .inl (Nat.zero_le _)
  · rw [← Option.some.inj go]; exact .inr ⟨rfl,rfl,rfl⟩

/-- Whoever calls an account from outside pays it. -/
theorem enter_paid_other (act : step p = .enter t) (other : t.child.owner ≠ p.env.owner) : Paid t.entry t.child :=
  (enter_paid act).resolve_right fun h => other h.2.1

end Hence.Core.Sound
