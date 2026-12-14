import FormalEVM.IR.Auto.Remote.Link

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed

variable {σ : Type} {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {prog : DSL.Fixed.Flow (Result σ)} {obs : List Observation} {a : Outcome}

/-- Unsupported execution is only reachable through a real, paid, in-depth
    external site. It is never classified as an ABI rejection. -/
theorem Handles.missing (ok : Handles j f held Q obs prog none) :
    ∃ history req p target, Sent j f held history req p target ∧
      j.depth+1 ≤ 1024 ∧ run (StaticRead.entry p target) (StaticRead.child p target (calldata req)) = none := by
  generalize h : (none : Option Outcome) = out at ok
  induction ok with
  | unsupported site depth missing => exact ⟨_,_,_,_,site,depth,missing⟩
  | deep _ _ _ ih | answered _ _ _ _ _ ih => exact ih h
  | _ => contradiction

/-- A failed invocation restores the complete journal, including changes from
    all earlier calls, warm accesses and the transient guard. -/
theorem Handles.rollback (ok : Handles j f held Q obs prog (some a))
    (failure : a.exit.success = false) :
    a.pending = j ∧ (a.exit = .reverted [] ∨ (a.exit = .exception ∧ a.gasLeft = 0)) := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted => cases h; exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  | denied => cases h; exact ⟨rfl,.inl rfl⟩
  | returned => cases h; contradiction
  | unsupported => contradiction
  | deep _ _ _ ih | answered _ _ _ _ _ ih => exact ih h

/-- All successful executions restore the guard to its entry value and update
    the persistent state only at the owner's storage projection. -/
theorem Handles.result (ok : Handles j f held Q obs prog (some a))
    (success : a.exit.success = true) :
    ∃ res t raw, a.exit = .returned raw ∧ a.pending.depth = j.depth ∧
      a.pending.ledger = (patch j f.owner t).ledger ∧ Q res t raw := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted | denied => cases h; contradiction
  | returned depth state post => cases h; exact ⟨_,_,_,rfl,depth,state,post⟩
  | unsupported => contradiction
  | deep _ _ _ ih | answered _ _ _ _ _ ih => exact ih h

end FormalEVM.IR.Auto.FrameProof.Remote
