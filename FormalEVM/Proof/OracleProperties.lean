import FormalEVM.Proof.OracleABI

namespace FormalEVM.Proof.OracleClient
open World World.Execution LibraryClient DSL.Forward
variable {s : Spec} {a : Address} {j : State} {f : Frame} {out : Outcome}
set_option maxHeartbeats 350000

private def Safe (j : State) (out : Outcome) :=
  out.pending.ledger = j.ledger ∧ ∀ o ∈ out.observed, o.frame.readOnly = true

private theorem localFailure (j : State) (gas fee : Nat) :
    Safe j (refuse j gas fee []) := by
  unfold refuse
  split <;> simp [Safe]

private theorem children (b : Outcome) (same : b.pending.ledger = j.ledger)
    (nested : ∀ o ∈ b.observed, o.frame.readOnly = true) :
    Safe j (afterChild a j f b) := by
  have unchanged : (b.finish (j.touch a)).ledger = j.ledger := by
    unfold Attempt.finish
    split
    · exact same
    · rfl
  unfold afterChild
  dsimp only
  unfold finish
  split
  · split <;> simp [Safe,unchanged,LibraryCall.child] <;> exact nested
  · unfold refuse
    split <;> simp [Safe,LibraryCall.child] <;> exact nested

/-- Even a nonstatic entry cannot change the ledger. Every recorded nested
    frame, including callbacks on paths eventually rolled back, is static. -/
theorem Refines.isolated (h : Refines s a j f out) :
    out.pending.ledger = j.ledger ∧ ∀ o ∈ out.observed, o.frame.readOnly = true := by
  have run := h.exactRun
  unfold model at run
  split at run
  · dsimp only at run
    split at run
    · subst out
      simp
    · split at run
      · subst out
        exact localFailure _ _ _
      · obtain ⟨b,_,unchanged,_,nested,rfl⟩ := run
        exact children b unchanged nested
  · subst out
    exact localFailure _ _ _

private theorem failed (j : State) (gas fee : Nat) (data : EVM.Bytes) :
    (refuse j gas fee []).exit ≠ .returned data := by
  unfold refuse
  split <;> nofun

theorem Refines.called (h : Refines s a j f out) {data : EVM.Bytes}
    (success : out.exit = .returned data) : Requested (selector s) a j f := by
  have run := h.exactRun
  unfold model at run
  split at run
  next hit =>
    dsimp only at run
    split at run
    · subst out
      contradiction
    next enough =>
      split at run
      · subst out
        exact (failed _ _ _ _ success).elim
      next depth =>
        exact ⟨hit,Nat.le_of_not_lt (not_or.mp enough).1,
          Nat.le_of_not_lt (not_or.mp enough).2,Nat.le_of_not_lt depth⟩
  · subst out
    exact (failed _ _ _ _ success).elim

/-- Every successful outer return is a complete ABI word and has the
    requested meaning, conditional only on the visible dependency premise. -/
theorem Refines.returned (h : Refines s a j f out) {data : EVM.Bytes}
    (success : out.exit = .returned data) :
    ∃ n, n < 2^256 ∧ data = EVM.write 32 n ∧
      s.behavior (x (Pure.input f)) (y (Pure.input f)) (.returned n) := by
  obtain ⟨_,b,_,_,policy,_,result⟩ := h.observation (h.called success)
  rw [success] at result
  cases hr : decode b.exit with
  | returned n =>
    have ok := wellFormed b.exit
    rw [hr] at policy ok result
    exact ⟨n,of_decide_eq_true ok,by simpa [Spec.outcome,encode] using result,policy⟩
  | _ =>
    all_goals rw [hr] at result
    all_goals simp [Spec.outcome,encode] at result

end FormalEVM.Proof.OracleClient
