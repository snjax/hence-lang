import Hence.World.ExecutionCall

/- Every completing execution, including calls to unknown bytecode.
   Unsupported instructions still require a separate totality proof. -/
namespace Hence.World.Execution
open Calls

variable [H : EVM.Hash]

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

private def Safe (p : Process) : Action → Prop
  | .next q => q.env.gas ≤ p.env.gas ∧ q.observations = p.observations ∧
      (p.env.readOnly = true → q.env.readOnly = true ∧ q.journal.ledger = p.journal.ledger)
  | .enter t => beginCall p = .entered t
  | .halt _ left => left ≤ p.env.gas
  | .unsupported => True

omit H in
private theorem advance_safe (p : Process) (g guard : Nat) (cpu : EVM.Frame) (j : State)
    (same : p.env.readOnly = true → j.ledger = p.journal.ledger) :
    Safe p (advance p g guard cpu j) := by
  unfold advance
  split
  · exact Nat.zero_le _
  · exact ⟨Nat.sub_le .., rfl, fun ro => ⟨ro, same ro⟩⟩

omit H in
private theorem copy_safe (p : Process) (bs dst off size rest) {mem : Bool} :
    Safe p (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · exact Nat.zero_le _
  · exact advance_safe _ _ _ _ _ (fun _ => rfl)

omit H in
private theorem call_safe (p : Process) {b} (h : dial p = b) :
    match b with
    | .refused q => Safe p (.next q)
    | .entered t => t.suspended.env.readOnly = p.env.readOnly
    | _ => True := by
  unfold dial at h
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
      refine ⟨?_, by simp [finishCall], fun ro => ⟨ro, rfl⟩⟩
      change p.env.gas - overhead p msg - forwarded _ msg.requested +
        (forwarded _ msg.requested + stipend msg) ≤ _
      have fee : stipend msg < overhead p msg := by
        unfold stipend overhead
        dsimp only
        split <;> split <;> omega
      unfold forwarded
      omega
    · cases h; rfl

omit H in
private theorem answer_safe {p : Process} {t : Call} {a : Outcome} (h : beginCall p = .answered t a) :
    Safe p (.next (finishCall t a)) := by
  have it := answered h
  have facts := dialled it.dials
  have afford := facts.affordable
  have left := it.gas
  rw [frame_gas facts.dispatch] at left
  refine ⟨?_,?_,fun ro => ⟨(call_safe p it.dials).trans ro,by rw [it.journal]; rfl⟩⟩
  · change t.suspended.env.gas + a.gasLeft ≤ p.env.gas
    rw [facts.reserved]
    have fee : stipend t.msg < overhead p t.msg := by
      unfold stipend overhead
      dsimp only
      split <;> split <;> omega
    unfold forwarded at left ⊢
    omega
  · change t.suspended.observations ++ a.observed = _
    rw [it.silent,List.append_nil,facts.history]

omit H in
private theorem extra_safe (p : Process) : Safe p (extra p) := by
  unfold extra
  dsimp only
  split <;> first
    | exact advance_safe _ _ _ _ _ (fun _ => rfl)
    | exact copy_safe ..
    | exact Nat.zero_le _
    | skip
  · split
    · exact Nat.zero_le _
    · exact copy_safe ..
  · split
    · exact Nat.zero_le _
    · next rw => exact advance_safe _ _ _ _ _ (fun ro => False.elim (rw ro))
  · split
    · exact Nat.zero_le _
    · next q h => exact call_safe p (begin_refused h)
    · next q h => exact answer_safe h
    · next t h => exact h
    · trivial

private theorem step_safe (p : Process) : Safe p (step p) := by
  unfold step
  split
  · next _ _ _ s h =>
      apply advance_safe
      intro ro
      obtain ⟨cur, ref, logs⟩ := storage_static h ro
      have same : (fun addr => if addr = p.env.owner then s.current else
          p.journal.ledger.state.current addr) = p.journal.ledger.state.current := by
        funext addr
        split
        · subst addr; exact cur
        · rfl
      simp only [patch, same, ref, logs, project]
  · split
    · exact Nat.zero_le _
    · exact Nat.sub_le ..
  · exact Nat.zero_le _
  · exact extra_safe p


private def StaticHistory (obs : List Observation) : Prop :=
  ∀ o ∈ obs, o.frame.readOnly = true

private theorem drive_safe {entry p a n} (run : drive entry n p = some a) :
    a.gasLeft ≤ p.env.gas ∧ (p.env.readOnly = true → p.journal.ledger = entry.ledger →
      StaticHistory p.observations → a.pending.ledger = entry.ledger ∧ StaticHistory a.observed) := by
  induction n generalizing entry p a with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at run
    have ok := step_safe p
    cases act : step p <;> rw [act] at ok run <;> simp only [Safe] at ok run
    case unsupported => contradiction
    case next q =>
      obtain ⟨paid,obs,next⟩ := ok
      obtain ⟨gas,rest⟩ := ih run
      refine ⟨Nat.le_trans gas paid, fun ro same history => ?_⟩
      exact rest (next ro).1 ((next ro).2.trans same) (obs.symm ▸ history)
    case halt e left =>
      cases run
      exact ⟨ok, fun _ same history => ⟨by simp [close]; split <;> first | assumption | rfl, history⟩⟩
    case enter t =>
      split at run
      · contradiction
      cases child : drive t.entry n (start t.entry t.child) with
      | none => rw [child] at run; contradiction
      | some b =>
        rw [child] at run
        change drive entry n (resume t b) = some a at run
        obtain ⟨gas,sub⟩ := ih child
        obtain ⟨cost,tail⟩ := ih run
        have less : (resume t b).env.gas < p.env.gas := decrease ok (a := b) gas
        refine ⟨Nat.le_trans cost (Nat.le_of_lt less), fun ro same history => ?_⟩
        obtain ⟨static,ledger⟩ := static_entry ok ro
        obtain ⟨unchanged,observed⟩ := sub static rfl (by simp [StaticHistory,start])
        have suspended : t.suspended.env.readOnly = p.env.readOnly := call_safe _ (begin_entered ok).1
        apply tail (suspended.trans ro)
        · simp only [resume,finishCall,Attempt.finish]
          split
          · exact unchanged.trans (ledger.trans same)
          · rw [(entered ok).touch]; exact same
        · simp only [resume,finishCall,(entered ok).history]
          intro o member
          rcases List.mem_append.mp member with earlier | later
          · exact history o earlier
          rcases List.mem_cons.mp later with immediate | nested
          · subst o; exact static
          · exact observed o nested

variable {j : State} {f : Frame} {a : Outcome}

theorem drive_metered {fuel : Nat} {p : Process} (h : drive j fuel p = some a) :
    a.gasLeft ≤ p.env.gas := (drive_safe h).1

theorem historyNext {p q : Process} (move : step p = .next q) :
    q.observations = p.observations := by
  have valid := step_safe p
  rw [move] at valid
  exact valid.2.1

theorem historyEnter {p : Process} {t : Call} (move : step p = .enter t) :
    t.suspended.observations = p.observations := by
  have valid := step_safe p
  rw [move] at valid
  exact (entered valid).history

theorem metered (h : run j f = some a) : a.gasLeft ≤ f.gas := by
  unfold run at h
  split at h <;> first | contradiction | exact (drive_safe h).1

/-- Ledger equality covers persistent and transient slots, balances, code, nonce,
    logs and the refund counter. A static subtree can still warm accounts/slots. -/
theorem readOnly (h : run j f = some a) (ro : f.readOnly = true) :
    a.pending.ledger = j.ledger ∧ ∀ o ∈ a.observed, o.frame.readOnly = true := by
  unfold run at h
  split at h
  · contradiction
  exact (drive_safe h).2 ro rfl (by simp [StaticHistory,start])

end Hence.World.Execution
