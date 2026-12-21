import Hence.World.Gate
import Hence.World.ExecutionHistory

/-! Local frame conditions for the call-tree proofs. -/
namespace Hence.World.Execution.Gate
open Calls

/-- Code and both storage spaces of one owner. Independent of warming, gas,
    refunds, other addresses and the (provisional) transfer of call value. -/
structure Frozen (owner : Address) (base now : Ledger Accounts) : Prop where
  code : now.code owner = base.code owner
  persistent : now.state.current owner = base.state.current owner
  transient : now.state.transient owner = base.state.transient owner
  original : now.state.original owner = base.state.original owner

structure Intact (owner : Address) (base now : Ledger Accounts) : Prop extends
    Frozen owner base now where
  balance : now.balance owner = base.balance owner

variable {pool : Address} {a b c : Ledger Accounts} {p q : Process} {t : Call}

theorem Intact.refl (pool : Address) (a : Ledger Accounts) : Intact pool a a :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem Intact.trans (x : Intact pool a b) (y : Intact pool b c) : Intact pool a c :=
  ⟨⟨y.code.trans x.code,y.persistent.trans x.persistent,y.transient.trans x.transient,
    y.original.trans x.original⟩, y.balance.trans x.balance⟩

private theorem storage_static {c i e f s g guard cpu out}
    (h : EVM.Storage.step c i e f s = .next g guard cpu out)
    (ro : e.static = true) :
    out.current = s.current ∧ out.refund = s.refund ∧ out.logs = s.logs := by
  unfold EVM.Storage.step at h
  split at h <;> try contradiction
  · cases h; exact ⟨rfl,rfl,rfl⟩
  unfold EVM.Storage.extra at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals try cases h; exact ⟨rfl,rfl,rfl⟩
  all_goals simp only [ro, ↓reduceIte] at h
  all_goals try contradiction
  split at h <;> try contradiction
  split at h <;> simp at h

structure Local (p q : Process) : Prop where
  owner : q.env.owner = p.env.owner
  mode : q.env.readOnly = p.env.readOnly
  static : p.env.readOnly = true → q.journal.ledger = p.journal.ledger
  foreign : ∀ a, a ≠ p.env.owner → Intact a p.journal.ledger q.journal.ledger

private def valid (p : Process) : Action → Prop
  | .next q => Local p q
  | .enter t => beginCall p = .entered t ∧ t.suspended.env.readOnly = p.env.readOnly
  | _ => True

private theorem advanced (p : Process) (gas guard : Nat) (cpu : EVM.Frame) (j : State)
    (ro : p.env.readOnly = true → j.ledger = p.journal.ledger)
    (other : ∀ a, a ≠ p.env.owner → Intact a p.journal.ledger j.ledger) :
    valid p (advance p gas guard cpu j) := by
  unfold advance
  split
  · trivial
  exact ⟨rfl, rfl, ro, other⟩

private theorem kept (p : Process) (gas guard : Nat) (cpu : EVM.Frame) (j : State)
    (same : j.ledger = p.journal.ledger) :
    valid p (advance p gas guard cpu j) := by
  exact advanced _ _ _ _ _ (fun _ => same) (fun _ _ => same.symm ▸ Intact.refl _ _)

private theorem copied (p : Process) (bs dst off size rest) {mem : Bool} :
    valid p (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  exact kept _ _ _ _ _ rfl

private theorem called (p : Process) {b} (h : beginCall p = b) :
    match b with
    | .refused q => Local p q
    | .entered t => t.suspended.env.readOnly = p.env.readOnly
    | _ => True := by
  unfold beginCall at h
  dsimp only at h
  split at h <;> try (cases h; trivial)
  next msg _ =>
    simp only [invoke] at h
    split at h
    · cases h; trivial
    split at h
    · cases h; trivial
    split at h
    · cases h
      exact ⟨rfl,rfl,fun _ => rfl,fun _ _ => Intact.refl _ _⟩
    · cases h; rfl

private theorem extra_valid (p : Process) : valid p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact kept _ _ _ _ _ rfl
    | exact copied ..
    | exact True.intro
    | skip
  · split
    · trivial
    · exact copied ..
  · split
    · trivial
    · next rw =>
        apply advanced _ _ _ _ _ (fun ro => False.elim (rw ro))
        intro a away
        refine ⟨⟨rfl,rfl,?_,rfl⟩,rfl⟩
        funext k
        simp [writeTransient,away]
  · split
    · trivial
    · next q h => exact called p h
    · next t h => exact ⟨h,called p h⟩
    · trivial

private theorem step_valid (p : Process) : valid p (step p) := by
  unfold step
  split
  · next _ _ _ s h =>
      apply advanced
      · intro ro
        obtain ⟨cur, ref, logs⟩ := storage_static h ro
        have same : (fun addr => if addr = p.env.owner then s.current else
            p.journal.ledger.state.current addr) = p.journal.ledger.state.current := by
          funext addr
          split
          · subst addr; exact cur
          · rfl
        simp only [patch, same, ref, logs, project]
      · intro a away
        exact ⟨⟨rfl, by simp [patch,away],rfl,rfl⟩,rfl⟩
  · split <;> exact True.intro
  · trivial
  · exact extra_valid p

theorem localStep (h : step p = .next q) : Local p q := by
  have facts := step_valid p
  rw [h] at facts
  exact facts

theorem localEnter (h : step p = .enter t) :
    beginCall p = .entered t ∧ t.suspended.env.readOnly = p.env.readOnly := by
  have facts := step_valid p
  rw [h] at facts
  exact facts

/-- A call from another owner can enter the pool only with the pool's code.
    In particular, DELEGATECALL cannot install a foreign storage owner. -/
theorem route {f c : Frame} {kind target args gas}
    (h : f.child kind target args gas = some c) (away : f.owner ≠ pool)
    (atPool : c.owner = pool) : c.codeAt = pool := by
  cases kind <;> simp only [Frame.child] at h
  · split at h <;> cases h
    exact atPool
  · cases h; exact atPool
  · cases h; contradiction

theorem callRecipient (h : Entered p t) (paid : t.msg.transfer ≠ 0) :
    t.child.owner = t.msg.target := by
  have route := h.dispatch
  unfold Message.transfer at paid
  cases e : t.msg.kind <;> rw [e] at route paid <;> try contradiction
  simp only [Frame.child] at route
  split at route <;> try contradiction
  rw [← Option.some.inj route]

theorem entry_frozen (h : Entered p t) (now : Frozen pool a p.journal.ledger) :
    Frozen pool a t.entry.ledger := by
  unfold Ticket.entry Ledger.transfer
  dsimp only
  rw [h.touch]
  split <;> exact ⟨now.code,now.persistent,now.transient,now.original⟩

theorem entry_intact (h : Entered p t) (now : Intact pool a p.journal.ledger)
    (outside : p.env.owner ≠ pool) (away : t.child.owner ≠ pool) :
    Intact pool a t.entry.ledger := by
  refine ⟨entry_frozen h now.toFrozen,?_⟩
  simp only [Ticket.entry,Ledger.transfer,h.touch,h.owner,Journal.touch]
  split
  · exact now.balance
  next no =>
    have different : t.msg.target ≠ pool := by
      rw [← callRecipient h (fun z => no (.inl z))]
      exact away
    simp only [Ne.symm outside,Ne.symm different,↓reduceIte]
    exact now.balance

/-- A frame with no observations cannot have entered a child, even if
    it reverted. Thus any nested inspection is vacuous. -/
theorem noCalls {x y : Inspection} {j : State} {a : Outcome}
    (tree : Watched x j p a) (empty : a.observed = []) : Watched y j p a := by
  induction tree with
  | next move _ ih => exact .next move (ih empty)
  | halt stop => exact .halt stop
  | @enter j p t a b _ _ _ _ rest _ _ =>
    obtain ⟨visits,h,_⟩ := rest.observations
    simp [empty,resume,finishCall] at h

end Hence.World.Execution.Gate
