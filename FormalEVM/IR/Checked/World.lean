import FormalEVM.IR.Checked.Return
import FormalEVM.World.Reject

namespace FormalEVM.IR.Checked
open World World.Execution

/-- For every gas budget and snapshot, reject or resume the actual
    continuation. Exhausting the budget at the revert site is exceptional. -/
def dispatch (j : State) (p : Process) (ret : Nat) (tail : List Nat)
    (paid : Nat) : Option Nat → Option Outcome
  | none => Gate.rejected j p (paid+5)
  | some y =>
    if p.env.gas < paid then some ⟨j,.exception,0,p.observations⟩
    else eval j (next p paid ⟨ret,y::tail,p.cpu.memory⟩ p.journal)

variable {p : Process} {pc reject ret paid : Nat} {xs tail : List Nat}
  {result : Option Nat} {m : Bytes}

theorem Returned.eval
    (path : Returned (image p) (Pure.input p.env) m tail reject ret pc xs paid result)
    (cpu : p.cpu = ⟨pc,xs++ret::tail,m⟩)
    (deny : Gate.Deny (image p) reject) (j : State) :
    Execution.eval j p = dispatch j p ret tail paid result := by
  cases result with
  | none =>
    obtain ⟨ys,len,run⟩ := path
    rw [←cpu] at run
    exact deny.eval run len j
  | some y =>
    have run := path.2
    rw [←cpu,show m = p.cpu.memory by rw [cpu]] at run
    have path := Gate.Linear.pure run
    rw [dispatch]
    split
    · exact path.low (by assumption) j
    · exact path.paid (by omega) j

end FormalEVM.IR.Checked
