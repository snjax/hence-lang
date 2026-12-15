import FormalEVM.World.Gate

namespace FormalEVM.World.Execution.Gate
variable {p q : Process} {cost more : Nat}

def finalResult (j : State) (p : Process) (cost : Nat) (endState : State) (ex : Exit) : Option Outcome :=
  if p.env.gas < cost then some ⟨j,.exception,0,p.observations⟩
  else some ⟨if ex.success then endState else j,ex,p.env.gas-cost,p.observations⟩

theorem Linear.finish (path : Linear p cost q) {j s : State} {ex : Exit}
    (last : eval j q = finalResult j q more s ex) :
    eval j p = finalResult j p (cost+more) s ex := by
  unfold finalResult at *
  by_cases paid : cost ≤ p.env.gas
  · rw [path.paid paid j,last,path.gas,path.seen,Nat.sub_sub]
    simp only [
      show p.env.gas - cost < more ↔ p.env.gas < cost+more by omega]
  · rw [path.low (by omega) j,ite_eq_left (by omega)]

theorem Linear.returned (path : Linear p cost q) {data : Bytes}
    (halted : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 false data) (j : State) :
    eval j p = finalResult j p cost q.journal (.returned data) := by
  unfold finalResult
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    simpa only [path.gas,path.seen,Nat.sub_zero,close,Exit.success,Bool.false_eq_true,↓reduceIte]
      using halt (halt_pure halted (Nat.zero_le _)) j

end FormalEVM.World.Execution.Gate
