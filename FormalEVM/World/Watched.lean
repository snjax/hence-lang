import FormalEVM.World.ExecutionHistory

namespace FormalEVM.World.Execution
open Calls
set_option maxRecDepth 5000

variable {j : State} {p q : Process} {t : Call} {a : Outcome} {policy other : Inspection}

private theorem refused (h : beginCall p = .refused q) : q.observations = p.observations := by
  unfold beginCall at h
  dsimp only at h
  split at h <;> try contradiction
  unfold invoke at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact List.append_nil _

private def Update (p : Process) : Action → Prop
  | .next q => q.observations = p.observations
  | .enter t => t.suspended.observations = p.observations
  | _ => True

private theorem ordinary (p : Process) (g k : Nat) (b : EVM.Frame) (j : State) :
    Update p (advance p g k b j) := by unfold advance; split <;> simp [Update]

private theorem copied (p : Process) (data : Bytes) (to off size : Nat) (stack : List Nat) :
    Update p (copy p data to off size stack) := by
  unfold copy
  dsimp only
  split
  · trivial
  exact ordinary ..

set_option maxHeartbeats 400000 in
private theorem update (p : Process) : Update p (step p) := by
  unfold step
  split
  · exact ordinary ..
  · split <;> exact True.intro
  · exact True.intro
  unfold extra
  dsimp only
  split <;> first | exact ordinary .. | exact copied .. | exact True.intro | skip
  all_goals split <;> first | exact ordinary .. | exact copied .. | exact True.intro |
    exact (entered (by assumption : beginCall p = .entered _)).history | apply refused; assumption

theorem historyNext (move : step p = .next q) : q.observations = p.observations :=
  show Update p (.next q) from move ▸ update p

theorem historyEnter (move : step p = .enter t) : t.suspended.observations = p.observations :=
  show Update p (.enter t) from move ▸ update p

/-- A flat trace which did not grow excludes every nested entry, including
    entries which eventually rolled back. Thus any inspection policy holds. -/
theorem Watched.quiet (tree : Watched policy j p a) (empty : a.observed = p.observations) :
    Watched other j p a := by
  induction tree with
  | next move _ ih => exact .next move (ih (empty.trans (historyNext move).symm))
  | halt stop => exact .halt stop
  | @enter j p t a b move _ _ child rest _ _ =>
    obtain ⟨visits,seen,_⟩ := rest.observations
    have hist := historyEnter move
    have len := congrArg List.length (empty.symm.trans seen)
    simp [resume,finishCall,hist] at len

/-- Expose the child of an actual entered CALL-family opcode. The return
    and the tail may independently fail. The combined budget of one
    observation means that both subtrees are free of further entries. -/
theorem Watched.single (tree : Watched policy j p a) (move : step p = .enter t)
    (small : a.observed.length ≤ 1) :
    ∃ b, Executed t.entry t.child b ∧ b.observed = [] ∧
      Watched other t.entry (start t.entry t.child) b ∧ Watched other j (resume t b) a := by
  cases tree with
  | next op => rw [move] at op; contradiction
  | halt op => rw [move] at op; contradiction
  | @enter _ _ _ _ b op ran _ child rest =>
    rw [move] at op
    cases op
    obtain ⟨visits,seen,_⟩ := rest.observations
    rw [seen] at small
    simp [resume,finishCall] at small
    have idle : b.observed = [] := List.length_eq_zero_iff.mp (by omega)
    have quiet : visits = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨b,ran,idle,child.quiet idle,rest.quiet (by simpa [quiet] using seen)⟩

end FormalEVM.World.Execution
