import FormalEVM.World.Metered
import FormalEVM.World.ExecutionHistory

namespace FormalEVM.World.Execution
open Calls
set_option maxRecDepth 5000

variable {j : State} {p q : Process} {t : Call} {a : Outcome} {policy other : Inspection}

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
