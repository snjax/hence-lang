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

/-- An explanation belongs to the stated program, possibly after replies.
    The Handles derivation additionally ties those replies to the executed children. -/
inductive Explanation (msg : String) : DSL.Fixed.Flow (Result σ) → Prop where
  | here : Explanation msg (.reason msg)
  | after {req : Request} {resume : Reply → DSL.Fixed.Flow (Result σ)} {reply : Reply} (i : Explanation msg (resume reply)) :
      Explanation msg (.call req resume)

/-- A failed invocation restores the complete journal, including changes from
    all earlier calls, warm accesses and the transient guard. -/
theorem Handles.rollback (ok : Handles init f Q j obs prog (some a))
    (failure : a.exit.success = false) :
    a.pending = init ∧ (a.exit = .reverted [] ∨ (a.exit = .exception ∧ a.gasLeft = 0) ∨
      ∃ msg, Explanation msg prog ∧ a.exit = .reverted (reasonData msg)) := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted => cases h; exact ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
  | denied => cases h; exact ⟨rfl,.inl rfl⟩
  | explained => cases h; exact ⟨rfl,.inr (.inr ⟨_,.here,rfl⟩)⟩
  | returned => cases h; contradiction
  | unsupported => contradiction
  | deep _ _ _ ih | answered _ _ _ _ _ ih =>
    obtain ⟨pending,exit⟩ := ih h
    refine ⟨pending,Or.imp_right (Or.imp_right ?_) exit⟩
    rintro ⟨msg,reach,data⟩
    exact ⟨msg,.after reach,data⟩

/-- Programs with no error strings retain the empty-revert guarantee. -/
theorem Handles.rollback_empty (ok : Handles init f Q j obs prog (some a))
    (failure : a.exit.success = false) (silent : ∀ msg, ¬ Explanation msg prog) :
    a.pending = init ∧ (a.exit = .reverted [] ∨ (a.exit = .exception ∧ a.gasLeft = 0)) := by
  obtain ⟨pending,h | h | ⟨m,reachable,_⟩⟩ := ok.rollback failure
  · exact ⟨pending,.inl h⟩
  · exact ⟨pending,.inr h⟩
  · exact False.elim (silent m reachable)

/-- The entire stream left by the last mutable call (or the original
    stream) is followed by exactly the local events, in DSL order. The owner's
    persistent projection implements the DSL and its guard is free. -/
theorem Handles.result (ok : Handles init f Q j obs prog (some a))
    (success : a.exit.success = true)
    (free : j.ledger.state.transient f.owner 0 = 0) :
    ∃ (anchor : State) (res : Result σ) (t : Storage.State), a.exit = .returned [] ∧ a.pending.depth = j.depth ∧
      a.pending.ledger = (patch anchor f.owner t).ledger ∧
      a.pending.ledger.state.transient f.owner 0 = 0 ∧
      a.pending.ledger.state.logs = anchor.ledger.state.logs ++
        res.logs.map (Eventful.encodeLog f.owner.val) ∧ Q res t [] := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted | denied | explained => cases h; contradiction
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
