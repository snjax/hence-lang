import FormalEVM.Flash.Commit
import FormalEVM.Flash.Funding

namespace FormalEVM.Flash.Loan
open World World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {p : Process} {a n b due : Nat}

theorem overflowAbort (installed : image p = code) (cpu : p.cpu = ⟨372,[],mem n due b⟩)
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
    p.env.gas - 49 - price p n,p.observations⟩
  else ⟨j,.reverted (errorBytes b due),p.env.gas - 49 - 27,p.observations⟩

theorem settleCheck (p : Process) (n due b : Nat)
    (fits : due < EVM.modulus) (balance : b < EVM.modulus) :
    EVM.Storage.Plain code (Pure.input p.env) (context p.journal p.env)
      ⟨211,[],mem n due b⟩ (project p.journal p.env.owner) 49
      ⟨if b < due then 436 else 372,[],mem n due b⟩ (project p.journal p.env.owner) := by
  have route := Block.paidRoute (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) b (fee n) n due
  simp [EVM.words] at route
  exact EVM.Storage.join route (Block.solvent _ _ _ b (fee n) n due fits balance)

theorem resolve (installed : image p = code) (cpu : p.cpu = ⟨211,[],mem n due b⟩)
    (rw : p.env.readOnly = false) (addr : arg (Pure.input p.env) 4 = a)
    (fits : due < EVM.modulus) (balance : b < EVM.modulus) (word : n < EVM.modulus) :
    V1.Abort p ∨ (due ≤ b → tally p + fee n < EVM.modulus) ∧
      ∀ j, eval j p = some (outcome p j a n due b) := by
  let q := next p 49 ⟨if b < due then 436 else 372,[],mem n due b⟩ p.journal
  have check : Straight p 49 q := Straight.unchanged (by
    rw [cpu,installed]
    exact settleCheck p n due b fits balance)
  rcases V1.aborted check with stop|path
  · exact .inl stop
  by_cases low : b < due
  · have tail : q.cpu = ⟨436,[],mem n due b⟩ := by simp [q,next,low]
    rcases unpaid (p := q) installed tail balance with stop|failure
    · exact .inl (stop.prev path)
    refine .inr ⟨fun h => False.elim (Nat.not_le_of_gt low h),fun entry => ?_⟩
    rw [outcome,ite_eq_right (Nat.not_le_of_gt low)]
    exact path entry _ (failure entry)
  have tail : q.cpu = ⟨372,[],mem n due b⟩ := by simp [q,next,low]
  by_cases fit : tally p + fee n < EVM.modulus
  · rcases release (p := q) installed rw tail addr word fit with stop|success
    · exact .inl (stop.prev path)
    refine .inr ⟨fun _ => fit,fun entry => ?_⟩
    rw [outcome,ite_eq_left (Nat.le_of_not_gt low)]
    exact path entry _ (success entry)
  exact .inl ((overflowAbort (p := q) installed tail word fit).prev path)

end FormalEVM.Flash.Loan
