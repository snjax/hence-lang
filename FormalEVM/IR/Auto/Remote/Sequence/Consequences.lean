import FormalEVM.IR.Auto.Remote.Sequence.Link

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed

variable {σ : Type} {init j : State} {f : World.Frame} {Q : Postcondition σ}
  {prog : DSL.Fixed.Flow (Result σ)} {obs : List Observation} {a : Outcome}

/-- Unsupported execution is only reachable through a real, paid, in-depth
    external site. It is never classified as an ABI rejection. -/
theorem Handles.missing (ok : Handles init f Q j obs prog none) :
    ∃ anchor history req p target kind, Sent anchor f history req p target kind ∧
      anchor.depth+1 ≤ 1024 ∧ run (kind.entry p target) (kind.child p target req) = none := by
  generalize h : (none : Option Outcome) = out at ok
  induction ok with
  | unsupported site depth missing => exact ⟨_,_,_,_,_,_,site,depth,missing⟩
  | deep _ _ _ ih | answered _ _ _ _ _ ih => exact ih h
  | _ => contradiction

/-- A failed invocation restores the complete journal, including changes from
    all earlier calls, warm accesses and the transient guard. -/
theorem Handles.rollback (ok : Handles init f Q j obs prog (some a))
    (failure : a.exit.success = false) :
    a.pending = init ∧ (a.exit = .reverted [] ∨ (a.exit = .exception ∧ a.gasLeft = 0)) := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted => cases h; exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  | denied => cases h; exact ⟨rfl,.inl rfl⟩
  | returned => cases h; contradiction
  | unsupported => contradiction
  | deep _ _ _ ih | answered _ _ _ _ _ ih => exact ih h

/-- On success the log stream is exactly the one left by the last
    mutable call (or the input stream if there was none). The owner's
    persistent projection implements the DSL and its guard is free. -/
theorem Handles.result (ok : Handles init f Q j obs prog (some a))
    (success : a.exit.success = true)
    (free : j.ledger.state.transient f.owner 0 = 0) :
    ∃ anchor res t, a.exit = .returned [] ∧ a.pending.depth = j.depth ∧
      a.pending.ledger = (patch anchor f.owner t).ledger ∧
      a.pending.ledger.state.transient f.owner 0 = 0 ∧
      a.pending.ledger.state.logs = anchor.ledger.state.logs ∧ Q res t [] := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted | denied => cases h; contradiction
  | returned depth state continuity post =>
    cases h
    refine ⟨_,_,_,rfl,depth,state,?_,?_,post⟩
    · rw [state];exact free
    · rw [state];exact continuity
  | unsupported => contradiction
  | deep _ _ _ ih => exact ih free h
  | @answered _ _ _ _ _ _ kind _ _ _ _ _ _ _ ih =>
    cases kind
    · exact ih free h
    · exact ih (by simp [Kind.after,writeTransient]) h

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
