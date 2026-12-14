import FormalEVM.Flash.Commit
import FormalEVM.Flash.Funding

namespace FormalEVM.Flash.Loan
open World World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {p : Process} {a n b due : Nat}

theorem overflowAbort (installed : image p = code) (cpu : p.cpu = ⟨392,[],mem n due b⟩)
    (word : n < EVM.modulus) (high : ¬ tally p + fee n < EVM.modulus) : V1.Abort p := by
  let s := project p.journal p.env.owner
  let v := (fee n + s.current 0) % EVM.modulus
  let q := applyStorage p (loadCost s) ⟨72,[v],mem n due b⟩ (s.touch 0)
  have h : Straight p (loadCost s) q := Straight.storage (by
    rw [installed,cpu]; exact overflow _ _ _ n due b word high)
  rcases V1.aborted h with stop|path
  · exact stop
  exact (revertOne (p := q) (x := v) (m := mem n due b) installed rfl).prev path

def outcome (p : Process) (j : State) (a n due b : Nat) : Outcome :=
  if due ≤ b then ⟨final p a n,.returned (EVM.write 32 (fee n)),
    p.env.gas - 27 - price p n,p.observations⟩
  else ⟨j,.reverted (errorBytes b due),p.env.gas - 27 - 38,p.observations⟩

theorem resolve (installed : image p = code) (cpu : p.cpu = ⟨382,[],mem n due b⟩)
    (rw : p.env.readOnly = false) (addr : arg (Pure.input p.env) 4 = a)
    (fits : due < EVM.modulus) (balance : b < EVM.modulus) (word : n < EVM.modulus) :
    V1.Abort p ∨ (due ≤ b → tally p + fee n < EVM.modulus) ∧
      ∀ j, eval j p = some (outcome p j a n due b) := by
  let q := next p 27 ⟨if b < due then 456 else 392,[],mem n due b⟩ p.journal
  have check : Straight p 27 q := Straight.unchanged (by
    rw [cpu,installed]
    exact Block.solvent _ _ _ _ _ _ _ fits balance)
  rcases V1.aborted check with stop|path
  · exact .inl stop
  by_cases low : b < due
  · have tail : q.cpu = ⟨456,[],mem n due b⟩ := by simp [q,next,low]
    rcases unpaid (p := q) installed tail fits balance with stop|failure
    · exact .inl (stop.prev path)
    refine .inr ⟨fun h => False.elim (Nat.not_le_of_gt low h),fun entry => ?_⟩
    rw [outcome,ite_eq_right (Nat.not_le_of_gt low)]
    exact path entry _ (failure entry)
  have tail : q.cpu = ⟨392,[],mem n due b⟩ := by simp [q,next,low]
  by_cases fit : tally p + fee n < EVM.modulus
  · rcases release (p := q) installed rw tail addr word fit with stop|success
    · exact .inl (stop.prev path)
    refine .inr ⟨fun _ => fit,fun entry => ?_⟩
    rw [outcome,ite_eq_left (Nat.le_of_not_gt low)]
    exact path entry _ (success entry)
  exact .inl ((overflowAbort (p := q) installed tail word fit).prev path)

end FormalEVM.Flash.Loan
