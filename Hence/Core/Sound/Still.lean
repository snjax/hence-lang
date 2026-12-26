import Hence.Core.Sound.Create

/-! Static frames. No instruction of a read-only frame changes the ledger, and
whatever it enters is read-only and gets no ether. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage

variable {p q : Process} {t : Call}

/-- What an instruction of a read-only frame may do. -/
private def Still (p : Process) : Action → Prop
  | .next q => q.env.readOnly = p.env.readOnly ∧
    (p.env.readOnly = true → q.journal.ledger = p.journal.ledger)
  | _ => True

private theorem advance_still {cost guard : Nat} {cpu : EVM.Frame} {k : State}
    (same : p.env.readOnly = true → k.ledger = p.journal.ledger) : Still p (advance p cost guard cpu k) := by
  unfold advance
  split
  · trivial
  · exact ⟨rfl,same⟩

private theorem copy_still (bs dst off size rest) {mem : Bool} : Still p (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  · exact advance_still fun _ => rfl

private theorem refused_still (h : beginCall p = .refused q) : Still p (.next q) := by
  replace h := begin_refused h
  unfold dial at h
  dsimp only at h
  split at h <;> try contradiction
  simp only [invoke] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl,fun _ => rfl⟩

private theorem answered_still {t : Call} {a : Outcome} (h : beginCall p = .answered t a) :
    Still p (.next (finishCall t a)) := by
  have it := answered h
  have same := (dialled_shape it.dials).1
  exact ⟨show t.suspended.env.readOnly = _ by rw [same],fun _ => by rw [it.journal]; rfl⟩

private theorem extra_still : Still p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact advance_still fun _ => rfl
    | exact copy_still ..
    | trivial
    | skip
  all_goals split <;> first
    | exact copy_still ..
    | trivial
    | exact refused_still (by assumption)
    | exact answered_still (by assumption)
    | exact advance_still fun ro => absurd ro (by assumption)

/-- The storage interpreter obeys the static flag. -/
private theorem storage_still [H : Hash] {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env}
    {f g : EVM.Frame} {s u : EVM.Storage.State} {cost guard : Nat} (ro : e.static = true)
    (h : EVM.Storage.step c i e f s = .next cost guard g u) :
    u.current = s.current ∧ u.refund = s.refund ∧ u.logs = s.logs := by
  unfold EVM.Storage.step at h
  split at h <;> try contradiction
  · cases h; exact ⟨rfl,rfl,rfl⟩
  · unfold EVM.Storage.extra at h
    dsimp only at h
    rw [ro] at h
    split at h
    · cases h; exact ⟨rfl,rfl,rfl⟩
    · cases h; exact ⟨rfl,rfl,rfl⟩
    · contradiction
    · cases h; exact ⟨rfl,rfl,rfl⟩
    all_goals try contradiction
    split at h <;> try contradiction
    split at h <;> contradiction

variable [H : Hash]

private theorem step_still : Still p (step p) := by
  unfold step
  split
  next cost guard b s h =>
    refine advance_still fun ro => ?_
    have ⟨cur,ref,logs⟩ := storage_still (by exact ro) h
    have same : (fun addr => if addr = p.env.owner then s.current else
        p.journal.ledger.state.current addr) = p.journal.ledger.state.current := by
      funext a
      split
      next e => subst e; exact cur
      · rfl
    simp only [patch,same,ref,logs,project]
  · split <;> trivial
  · trivial
  · exact extra_still

/-- One instruction, CREATE included, leaves every account of a static frame alone. -/
theorem still_next (ro : p.env.readOnly = true) (h : LocalCreate.step p = .next q) :
    q.env.readOnly = true ∧ q.journal.ledger = p.journal.ledger := by
  by_cases c : Creates p
  · unfold Creates at c
    rw [LocalCreate.step,ite_eq_left c] at h
    split at h
    · unfold LocalCreate.create at h
      dsimp only at h
      rw [ite_eq_left (.inl ro)] at h
      contradiction
    · contradiction
  · rw [step_plain c] at h
    have := step_still (p := p)
    rw [h] at this
    exact ⟨this.1.trans ro,this.2 ro⟩

/-- A static frame enters static frames only, and pays nothing. -/
theorem still_enter (ro : p.env.readOnly = true) (h : step p = .enter t) :
    t.child.readOnly = true ∧ t.entry.ledger = p.journal.ledger ∧
    t.suspended.env.readOnly = true ∧ t.suspended.journal.ledger = p.journal.ledger ∧ t.msg.transfer = 0 := by
  have come := entered_step h
  have e := entered come
  have free : t.msg.transfer = 0 := by
    have route := e.dispatch
    unfold Frame.child at route
    unfold Message.transfer
    split at route
    next n k =>
      rw [k]
      rw [ro] at route
      dsimp only
      by_cases z : n = 0
      · exact z
      · simp [z] at route
    all_goals next k => rw [k]
  have paused : t.suspended.journal.ledger = p.journal.ledger := by rw [e.touch]; rfl
  refine ⟨Frame.static_transitive e.dispatch ro,?_,?_,paused,free⟩
  · change Ledger.transfer _ _ _ t.msg.transfer = _
    rw [free,paused]
    exact ite_eq_left (.inl rfl)
  · replace come := (begin_entered come).1
    unfold dial at come
    dsimp only at come
    split at come <;> try contradiction
    simp only [invoke] at come
    split at come <;> try contradiction
    split at come <;> try contradiction
    split at come <;> try contradiction
    cases come
    exact ro

end Hence.Core.Sound
