import Hence.Core.Sound.Calls
import Hence.Core.Sound.Create

/-! What a creation does to storage.

A contract that our code creates gets its first state in its own account. Everything else in the world keeps its storage:
the creator, all other accounts, and after a failed creation the new address too. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Sound

/-- The account has the same storage in both worlds, the transient one included. -/
def Untouched (j k : State) (a : Address) : Prop :=
  k.ledger.state.current a = j.ledger.state.current a ∧ k.ledger.state.transient a = j.ledger.state.transient a

/- The address is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.Create.address

variable [H : Hash] {p q : Process}

omit H in
private theorem finish_untouched {k : State} {addr : Address} {value : Nat} {out : EVM.Storage.Outcome}
    (h : LocalCreate.finish p k addr value out = .next q) :
    (∀ a, Untouched k q.journal a) ∨
    (∀ a, a ≠ addr → Untouched k q.journal a) ∧ q.cpu.stack.head? = some addr.val := by
  unfold LocalCreate.finish at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      refine .inr ⟨fun a other => ?_,rfl⟩
      unfold Untouched LocalCreate.install
      dsimp only
      rw [ite_eq_right other]
      unfold Ledger.transfer
      split <;> exact ⟨rfl,rfl⟩
    · cases h; exact .inl fun _ => ⟨rfl,rfl⟩
  · cases h; exact .inl fun _ => ⟨rfl,rfl⟩
  · cases h; exact .inl fun _ => ⟨rfl,rfl⟩
  · contradiction

/-- A CREATE changes the storage of the new account only, and none at all if the creator hears that it has failed.
    The address zero is excluded: the creator would take it for a failure. -/
theorem create_untouched (creates : Creates p) (go : LocalCreate.step p = .next q)
    (odd : (EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)).val ≠ 0) (a : Address)
    (other : (Talk.mk p (.created q)).reply (.create "" [] [] 0) ≠ .failed →
      a ≠ EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)) :
    Untouched p.journal q.journal a := by
  unfold LocalCreate.step at go
  have op : (Execution.image p)[p.cpu.pc]?.getD 0 = 0xf0 := creates
  rw [ite_eq_left op] at go
  split at go
  next value off size rest _ =>
    unfold LocalCreate.create at go
    dsimp only at go
    split at go
    · contradiction
    split at go
    · cases go; exact ⟨rfl,rfl⟩
    split at go
    · cases go; exact ⟨rfl,rfl⟩
    rcases finish_untouched go with all | ⟨rest_,top⟩
    · exact all a
    · refine rest_ a (other ?_)
      change _ = some (EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)).val at top
      unfold Talk.reply
      dsimp only
      match stack : q.cpu.stack with
      | [] => rw [stack] at top; cases top
      | x :: _ =>
        rw [stack] at top
        cases top
        intro bad
        split at bad
        · next h => cases h
        · next h => exact odd (List.cons.inj h).1
        · cases bad
  · contradiction

end Hence.Core
