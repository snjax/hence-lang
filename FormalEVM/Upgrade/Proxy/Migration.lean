import FormalEVM.Upgrade.Proxy.History

namespace FormalEVM.Upgrade.Proxy
open World World.Calls World.Execution World.Examples.Quota
set_option maxRecDepth 5000

variable {d : Addresses} {j : State} {f : Frame} {creator addr : Address} {s : DSL.State}
  {m : Method} {a : Outcome} {spent : Nat → Nat}

/-- The exact physical word image of a successful upgrade. The layout proof
    also covers every unallocated slot and the zero-initialized reserved slots. -/
theorem Ready.migrated (h : Ready d j f creator s)
    (hit : Matches .upgrade (Pure.input f)) (trace : Execution.run j f = some a)
    (ok : a.exit.success = true) :
    f.sender = creator ∧ s version = 1 ∧ f.readOnly = false ∧
    wordsOf (project a.pending f.owner) = layout.write (wordsOf (project j f.owner)) .tag 2 ∧
    Represents (project a.pending f.owner) (switched s) ∧ Carry s (switched s) ∧
    Reachable creator (switched s) ∧ protocol.invariant (switched s) ∧
    (∀ k, k ≠ 0 → a.pending.ledger.state.current f.owner k = j.ledger.state.current f.owner k) ∧
    (∀ u, a.pending.ledger.state.current f.owner (slot (.spent u)).val = 0) := by
  obtain ⟨m,post,done,eq,_⟩ := h.applied trace ok
  have methodEq := Upgrade.unique done.hit hit
  subst m
  obtain ⟨caller,first,writable⟩ := done.allowed
  have auth : f.sender = creator := Fin.ext (caller.trans (history h.reach).2.1)
  have changes : post.current = (Upgrade.migrated (project j f.owner)
      (Execution.context j f)).current := by
    funext k
    by_cases zero : k = 0
    · subst k
      have value : post.current 0 = 2 := done.model.atCell .tag
      exact value.trans (EVM.Storage.State.store_at _ _ _ _).symm
    · have same := done.frame k (by simp [target,zero])
      exact same.trans (EVM.Storage.State.store_other (checked (project j f.owner)) (Execution.context j f) zero).symm
  obtain ⟨sw,_,carry,reach,valid,frame,free⟩ :=
    migrateStorage h.reach h.represents first (Execution.context j f)
  rw [eq,stored]
  refine ⟨auth,first,writable,?_,done.model,carry,reach,valid,?_,?_⟩
  · unfold wordsOf
    rw [changes]
    exact sw
  · intro k ne
    change (project (committed d j f post) f.owner).current k = _
    rw [stored,changes]
    exact frame k ne
  · intro u
    change (project (committed d j f post) f.owner).current _ = _
    rw [stored,changes]
    exact free u

/-- A successful consume is charged to precisely the message sender.
    Counters here are derived from the history of raw calls and return bits. -/
def charge (f : Frame) (a : Outcome) (user : Nat) : Nat :=
  if a.exit.success ∧ Upgrade.dispatch (Pure.input f) = .ok .consume ∧ user = f.sender.val
  then arg (Pure.input f) 0 else 0

structure Held (d : Addresses) (j : State) (addr creator : Address) (basis : DSL.State)
    (spent : Nat → Nat) : Prop extends Live d j addr creator where
  exactState : ∃ s, Reachable creator s ∧ Represents (project j addr) s ∧
    s version = 2 ∧ (∀ u, s (limit u) = basis (limit u)) ∧ (∀ u, s (used u) = spent u)

theorem Ready.holds (h : Ready d j f creator s)
    (hit : Matches .upgrade (Pure.input f)) (trace : Execution.run j f = some a)
    (ok : a.exit.success = true) :
    Held d a.pending f.owner creator s (fun _ => 0) := by
  obtain ⟨_,_,_,_,model,carry,reach,_⟩ := h.migrated hit trace ok
  exact ⟨h.next trace,_,reach,model,carry.1,fun u => carry.2.1 _ (by simp [limit,version]),
    carry.2.2⟩

theorem Held.step (prev : Held d j f.owner creator s spent) (active : f.codeAt = f.owner)
    (trace : Execution.run j f = some a) :
    Held d a.pending f.owner creator s (fun u => spent u + charge f a u) := by
  obtain ⟨t,reach,rep,two,caps,debits⟩ := prev.exactState
  have h : Ready d j f creator t := ⟨prev.toLinked,active,prev.originals,reach,rep⟩
  refine ⟨h.next trace,?_⟩
  cases ok : a.exit.success with
  | false =>
    rw [h.rollback trace ok]
    exact ⟨_,reach,rep,two,caps,fun u => by simp [charge,ok,debits]⟩
  | true =>
    obtain ⟨m,_,done,eq,_⟩ := h.applied trace ok
    rw [eq,stored]
    refine ⟨_,done.reach,done.model,?_⟩
    have allowed := done.allowed
    have route := (Upgrade.dispatch_iff _ _).mpr done.hit
    cases m with
    | setLimit | upgrade => simp [Allowed,two] at allowed
    | available => exact ⟨two,caps,fun u => by simp [effect,charge,route,debits]⟩
    | consume =>
      refine ⟨?_,?_,?_⟩
      · simp [effect,DSL.replace,used,version] at two ⊢
        exact two
      · intro u
        simpa [effect,DSL.replace,limit,used] using caps u
      · intro u
        by_cases same : u = f.sender.val
        · subst u; simp [effect,DSL.replace,Execution.context,charge,ok,route,debits]
        · have diff := Ne.symm same
          simp [effect,DSL.replace,Execution.context,charge,ok,route,same,diff,used] at debits ⊢
          exact debits u

theorem Held.refresh {k : State} (prev : Held d j addr creator s spent)
    (linked : Linked d k addr) (same : k.ledger.state.current addr = j.ledger.state.current addr)
    (orig : ∀ i, i < EVM.modulus → k.ledger.state.original addr i < EVM.modulus) :
    Held d k addr creator s spent := by
  obtain ⟨t,reach,rep,rest⟩ := prev.exactState
  refine ⟨⟨linked,prev.installed.refresh same,orig⟩,_,reach,?_,rest⟩
  have eq : (project k addr).current = (project j addr).current := same
  refine ⟨?_,?_⟩
  · intro u hu; rw [eq]; exact rep.valid u hu
  · unfold wordsOf; rw [eq]; exact rep.model


/-- Every history beginning with one successful upgrade. No assumption on
    the next bytes, gas, static mode, depth or sender is needed. -/
inductive After (d : Addresses) (addr creator : Address) (basis : DSL.State) :
    State → (Nat → Nat) → Prop where
  | upgrade {j : State} {f : Frame} {a : Outcome}
      (owner : f.owner = addr) (ready : Ready d j f creator basis)
      (hit : Matches .upgrade (Pure.input f)) (trace : Execution.run j f = some a)
      (ok : a.exit.success = true) : After d addr creator basis a.pending (fun _ => 0)
  | call {j : State} {f : Frame} {a : Outcome} {spent : Nat → Nat}
      (prev : After d addr creator basis j spent)
      (owner : f.owner = addr) (active : f.codeAt = f.owner)
      (trace : Execution.run j f = some a) :
      After d addr creator basis a.pending (fun u => spent u + charge f a u)
  | refresh {j k : State} {spent : Nat → Nat}
      (prev : After d addr creator basis j spent)
      (linked : Linked d k addr)
      (same : k.ledger.state.current addr = j.ledger.state.current addr)
      (orig : ∀ i, i < EVM.modulus → k.ledger.state.original addr i < EVM.modulus) :
      After d addr creator basis k spent

theorem After.held (story : After d addr creator s j spent) :
    Held d j addr creator s spent := by
  induction story with
  | upgrade owner ready hit trace ok =>
    subst addr
    exact ready.holds hit trace ok
  | call _ owner active trace prev =>
    subst addr
    exact prev.step active trace
  | refresh _ linked same orig prev => exact prev.refresh linked same orig

def permits (s : DSL.State) (spent : Nat → Nat) (f : Frame) : Method → Prop
  | .setLimit | .upgrade => False
  | .available => True
  | .consume => spent f.sender.val + arg (Pure.input f) 0 ≤ s (limit f.sender.val) ∧
      f.readOnly = false

/-- Only a successful consume by a given address reduces that address's
    remaining rights. Views measure the original limit less these charges.
    This is a two-sided entitlement, including eventual success. -/
theorem After.rights (story : After d f.owner creator s j spent) (active : f.codeAt = f.owner)
    (hit : Matches m (Pure.input f)) :
    (∀ u : Address, spent u.val ≤ s (limit u.val)) ∧
    (∃ need, ∀ gas, (∃ a, Execution.run j {f with gas} = some a ∧ a.exit.success = true) ↔
      permits s spent f m ∧ j.depth < 1024 ∧ need ≤ gas) ∧
    (∀ a, Execution.run j f = some a → a.exit.success = true →
       a.exit = .returned (payload m (s (limit (arg (Pure.input f) 0)) -
                                      spent (arg (Pure.input f) 0)))) := by
  have prev := story.held
  obtain ⟨t,reach,rep,two,caps,debits⟩ := prev.exactState
  have h : Ready d j f creator t := ⟨prev.toLinked,active,prev.originals,reach,rep⟩
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [← debits,← caps]
    exact (invariant.mp (history reach).1).2.2.1 _ u.isLt
  · have eq : Permitted t j f m ↔ permits s spent f m := by
      cases m <;> simp [Permitted,Allowed,permits,Execution.context,two,caps,debits]
    simpa only [eq] using h.available hit
  · intro a trace ok
    obtain ⟨_,_,done,_,ret⟩ := h.applied trace ok
    have eq := Upgrade.unique done.hit hit
    rw [eq] at ret
    rw [ret]
    cases m <;> simp [payload,answer,caps,debits]

end FormalEVM.Upgrade.Proxy
