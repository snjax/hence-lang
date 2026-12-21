import Hence.World.ExecutionHistory

/-! Log provenance at frame boundaries. The checkpoint is an arbitrary
    journal, including a nonempty log accumulated by earlier siblings. -/
namespace Hence.World.Execution
open Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

private theorem storage_logs {code : Bytes} {input : EVM.Input} {e : EVM.Storage.Env}
    {f cpu : EVM.Frame} {s post : EVM.Storage.State} {cost guard : Nat}
    (h : EVM.Storage.step code input e f s = .next cost guard cpu post) :
    s.logs <+: post.logs := by
  unfold EVM.Storage.step at h
  split at h <;> try contradiction
  · cases h; exact List.prefix_refl _
  unfold EVM.Storage.extra at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals try cases h; exact List.prefix_refl _
  all_goals split at h <;> try contradiction
  all_goals try cases h; exact List.prefix_refl _
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact List.prefix_append _ _

section
variable {p q : Process}

private def KeepsLogs (p : Process) : Action → Prop
  | .next q => p.journal.ledger.state.logs <+: q.journal.ledger.state.logs
  | .enter t => beginCall p = .entered t
  | _ => True

private theorem keeps_refusal (h : beginCall p = .refused q) : KeepsLogs p (.next q) := by
  unfold beginCall at h
  dsimp only at h
  split at h <;> try contradiction
  unfold invoke at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact List.prefix_refl _

private theorem keeps_advance (p : Process) (cost guard : Nat) (cpu : EVM.Frame)
    (s : State) (same : p.journal.ledger.state.logs <+: s.ledger.state.logs) :
    KeepsLogs p (advance p cost guard cpu s) := by
  unfold advance
  split
  · trivial
  exact same

private theorem keeps_copy (p : Process) (data : Bytes) (to offset size : Nat) (stack : List Nat) {mem : Bool} :
    KeepsLogs p (copy p data to offset size stack mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  exact keeps_advance _ _ _ _ _ (List.prefix_refl _)

private theorem keeps_extra (p : Process) : KeepsLogs p (extra p) := by
  unfold extra
  dsimp only
  split <;> first | exact keeps_advance _ _ _ _ _ (List.prefix_refl _) | exact keeps_copy .. | exact True.intro | skip
  all_goals split <;> first | exact keeps_advance _ _ _ _ _ (List.prefix_refl _) | exact keeps_copy .. | exact True.intro | exact (by assumption : beginCall p = .entered _) | apply keeps_refusal; assumption

private theorem keeps (p : Process) : KeepsLogs p (step p) := by
  unfold step
  split
  · exact keeps_advance _ _ _ _ _ (storage_logs (by assumption))
  · split <;> exact True.intro
  · exact True.intro
  · exact keeps_extra _

end

variable {p : Process} {j : State} {f : Frame} {a : Outcome} {protect : Inspection}

theorem Watched.logs (h : Watched protect j p a)
    (before : j.ledger.state.logs <+: p.journal.ledger.state.logs) :
    j.ledger.state.logs <+: a.pending.ledger.state.logs := by
  induction h with
  | @next j p q a move _ ih =>
    have step := keeps p
    rw [move] at step
    exact ih (before.trans step)
  | halt =>
    simp only [close]
    split
    · exact before
    · exact List.prefix_refl _
  | @enter j p t a b move _ _ _ _ child rest =>
    have step := keeps p
    rw [move] at step
    have touch := (entered (show beginCall p = .entered t from step)).touch
    have inherited : t.entry.ledger.state.logs = p.journal.ledger.state.logs := by
      simp only [Ticket.entry,touch,Ledger.transfer]
      split <;> rfl
    have extended := child (List.prefix_refl _)
    apply rest
    simp only [resume,finishCall,Attempt.finish]
    split
    · rw [inherited] at extended
      exact before.trans extended
    · rw [touch]
      exact before

/-- No supported execution, including one with arbitrary nested CALL,
    STATICCALL and DELEGATECALL, can erase logs from its entry checkpoint. -/
theorem logs_prefix (ran : run j f = some a) :
    j.ledger.state.logs <+: a.pending.ledger.state.logs :=
  (watchRun (protect := fun _ _ _ => True) (fun _ _ => True.intro) rfl ran).2.1.logs (List.prefix_refl _)

end Hence.World.Execution
