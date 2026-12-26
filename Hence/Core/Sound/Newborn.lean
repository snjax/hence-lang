import Hence.Core.Sound.Calls
import Hence.Core.Sound.Create

/-! What a creation does to the world, apart from the new contract itself.

A new contract gets its code, its first state and the ether that its creator pays. Nobody else gets or pays anything,
and every other account keeps its storage and its code. A constructor that could do more, for example send ether away,
would break these statements. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Sound

/-- The account has the same storage in both worlds, the transient one included. -/
def Untouched (j k : State) (a : Address) : Prop :=
  k.ledger.state.current a = j.ledger.state.current a ∧ k.ledger.state.transient a = j.ledger.state.transient a

/-- The world `j` became `k` when `payer` created a contract at `me` and paid `value` to it. The code, the storage and the
    logs of the new contract are stated elsewhere. -/
structure Newborn (j k : State) (payer me : Address) (value : Nat) : Prop where
  /-- `value` goes from `payer` to `me`, and no other ether moves. See `Newborn.paid`. -/
  balance : k.ledger.balance = (j.ledger.transfer payer me value).balance
  /-- The EVM gives the new contract the nonce 1. -/
  nonce : k.ledger.nonce = fun a => if a = me then 1 else j.ledger.nonce a
  code : ∀ a, a ≠ me → k.ledger.code a = j.ledger.code a
  time : k.ledger.state.timestamp = j.ledger.state.timestamp
  storage : ∀ a, a ≠ me → Untouched j k a

/-- No account differs in `j` and `k`, and nothing was logged. -/
structure Unchanged (j k : State) : Prop where
  balance : k.ledger.balance = j.ledger.balance
  nonce : k.ledger.nonce = j.ledger.nonce
  code : k.ledger.code = j.ledger.code
  time : k.ledger.state.timestamp = j.ledger.state.timestamp
  logs : k.ledger.state.logs = j.ledger.state.logs
  storage : ∀ a, Untouched j k a

/-- The same in numbers. -/
theorem Newborn.paid {j k : State} {payer me : Address} {value : Nat} (h : Newborn j k payer me value) (apart : payer ≠ me)
    (funds : value ≤ j.ledger.balance payer) :
    k.ledger.balance payer + value = j.ledger.balance payer ∧ k.ledger.balance me = j.ledger.balance me + value ∧
      ∀ a, a ≠ payer → a ≠ me → k.ledger.balance a = j.ledger.balance a := by
  rw [h.balance]
  unfold Ledger.transfer
  by_cases zero : value = 0
  · subst zero
    rw [ite_eq_left (.inl rfl)]
    exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
  · rw [ite_eq_right (not_or.mpr ⟨zero,apart⟩)]
    refine ⟨?_,?_,fun a one two => ?_⟩ <;> dsimp only
    · rw [ite_eq_left rfl]; exact Nat.sub_add_cancel funds
    · rw [ite_eq_right apart.symm,ite_eq_left rfl]
    · rw [ite_eq_right one,ite_eq_right two]

/-- A transfer moves ether and does nothing else. -/
theorem transfer_apart {S : Type} (l : Ledger S) (a b : Address) (v : Nat) :
    (l.transfer a b v).state = l.state ∧ (l.transfer a b v).code = l.code ∧ (l.transfer a b v).nonce = l.nonce := by
  unfold Ledger.transfer
  split <;> exact ⟨rfl,rfl,rfl⟩

/-- The EVM has counted one more creation by `a`. The address of the next contract depends on this number. -/
def counted (j : State) (a : Address) : State :=
  {j with ledger := {j.ledger with nonce := fun b => if b = a then j.ledger.nonce b + 1 else j.ledger.nonce b}}

/- The address is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.Create.address

namespace Talk

/-- The address of the contract that a CREATE makes. -/
def fresh (v : Talk) : Address :=
  EVM.Create.address v.parent.env.owner (v.parent.journal.ledger.nonce v.parent.env.owner)

/-- The creator is at the depth limit, has less than `value`, or has created as many contracts as anybody can. Then the
    EVM does not even count the attempt. -/
def Halted (v : Talk) (value : Nat) : Prop :=
  let j := v.parent.journal
  j.depth + 1 > 1024 ∨ j.ledger.balance v.parent.env.owner < value ∨ j.ledger.nonce v.parent.env.owner ≥ 2^64 - 1

/-- What a CREATE that pays `value` changes in the world, if the creator hears this answer. A failed one changes only the
    number of attempts. -/
def Leaves (v : Talk) (value : Nat) : Spec.Reply → Prop
  | .failed _ => (v.Halted value → Unchanged v.parent.journal v.after) ∧
      (¬ v.Halted value → Unchanged (counted v.parent.journal v.parent.env.owner) v.after)
  | _ => ¬ v.Halted value ∧
      Newborn (counted v.parent.journal v.parent.env.owner) v.after v.parent.env.owner v.fresh value

end Talk

variable [H : Hash] {p q : Process}

omit H in
private theorem Unchanged.refl (j : State) : Unchanged j j := ⟨rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

omit H in
private theorem attempt_counted {j k : State} {a b : Address} (h : Unchanged (LocalCreate.attempt j a b) k) :
    Unchanged (counted j a) k := ⟨h.balance,h.nonce,h.code,h.time,h.logs,h.storage⟩

omit H in
private theorem install_newborn {j : State} {owner me : Address} {value : Nat} {code : Bytes} {post : EVM.Storage.State} :
    Newborn (counted j owner) (LocalCreate.install (LocalCreate.attempt j owner me) owner me value code post)
      owner me value := by
  have ⟨state,codes,nonces⟩ := transfer_apart (LocalCreate.attempt j owner me).ledger owner me value
  refine ⟨?_,?_,fun a other => ?_,?_,fun a other => ⟨?_,?_⟩⟩
  · change (Ledger.transfer (LocalCreate.attempt j owner me).ledger owner me value).balance = _
    unfold Ledger.transfer
    split <;> rfl
  · change (fun a => if a = me then 1 else (Ledger.transfer (LocalCreate.attempt j owner me).ledger owner me value).nonce a) = _
    rw [nonces]; rfl
  · change (if a = me then _ else (Ledger.transfer (LocalCreate.attempt j owner me).ledger owner me value).code a) = _
    rw [ite_eq_right other,codes]; rfl
  · change (Ledger.transfer (LocalCreate.attempt j owner me).ledger owner me value).state.timestamp = _
    rw [state]; rfl
  · change (if a = me then _ else (Ledger.transfer (LocalCreate.attempt j owner me).ledger owner me value).state.current a) = _
    rw [ite_eq_right other,state]; rfl
  · change (Ledger.transfer (LocalCreate.attempt j owner me).ledger owner me value).state.transient a = _
    rw [state]; rfl

omit H in
private theorem finish_leaves {k : State} {addr : Address} {value : Nat} {out : EVM.Storage.Outcome}
    (h : LocalCreate.finish p k addr value out = .next q) :
    (q.journal = k ∧ q.cpu.stack.head? = some 0) ∨
    (∃ code post, q.journal = LocalCreate.install k p.env.owner addr value code post) ∧ q.cpu.stack.head? = some addr.val := by
  unfold LocalCreate.finish at h
  split at h
  · dsimp only at h
    split at h
    · cases h; exact .inr ⟨⟨_,_,rfl⟩,rfl⟩
    · cases h; exact .inl ⟨rfl,rfl⟩
  · cases h; exact .inl ⟨rfl,rfl⟩
  · cases h; exact .inl ⟨rfl,rfl⟩
  · contradiction

omit H in
private theorem reply_zero (top : q.cpu.stack.head? = some 0) :
    (Talk.mk p (.created q)).reply (.create "" [] [] 0) = .failed q.returnData := by
  unfold Talk.reply
  dsimp only
  match stack : q.cpu.stack with
  | [] => rfl
  | x :: _ => rw [stack] at top; cases top; rfl

omit H in
private theorem reply_some {x : Nat} (top : q.cpu.stack.head? = some x) (some_ : x ≠ 0) :
    (Talk.mk p (.created q)).reply (.create "" [] [] 0) = .returned [x] := by
  unfold Talk.reply
  dsimp only
  match stack : q.cpu.stack with
  | [] => rw [stack] at top; cases top
  | 0 :: _ => rw [stack] at top; cases top; exact absurd rfl some_
  | (_+1) :: _ => rw [stack] at top; cases top; rfl

/-- What the machine does in a CREATE. The address zero is excluded: the creator would take it for a failure. -/
theorem create_leaves {value : Nat} {c : Bytes} (creates : Creates p) (go : LocalCreate.step p = .next q)
    (makes : (Talk.mk p (.created q)).makes = some (value,c)) (odd : (Talk.mk p (.created q)).fresh.val ≠ 0) :
    (Talk.mk p (.created q)).Leaves value ((Talk.mk p (.created q)).reply (.create "" [] [] 0)) := by
  unfold LocalCreate.step at go
  have op : (Execution.image p)[p.cpu.pc]?.getD 0 = 0xf0 := creates
  rw [ite_eq_left op] at go
  split at go
  next value' off size rest stack =>
    unfold Talk.makes at makes
    rw [stack] at makes
    cases makes
    unfold LocalCreate.create at go
    dsimp only at go
    split at go
    · contradiction
    split at go
    next halted =>
      cases go
      rw [reply_zero rfl]
      exact ⟨fun _ => .refl _,fun no => absurd halted no⟩
    next live =>
    split at go
    · cases go
      rw [reply_zero rfl]
      exact ⟨fun h => absurd h live,fun _ =>
        attempt_counted (b := EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)) (.refl _)⟩
    rcases finish_leaves go with ⟨same,top⟩ | ⟨⟨code,post,same⟩,top⟩
    · rw [reply_zero top]
      refine ⟨fun h => absurd h live,fun _ =>
        attempt_counted (b := EVM.Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)) ?_⟩
      change Unchanged _ q.journal
      rw [same]; exact .refl _
    · rw [reply_some top odd]
      refine ⟨live,?_⟩
      change Newborn _ q.journal _ _ _
      rw [same]; exact install_newborn
  · contradiction

end Hence.Core
