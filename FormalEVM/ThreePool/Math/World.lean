import FormalEVM.ThreePool.Math
import FormalEVM.World.Reject

namespace FormalEVM.ThreePool.Math
open World World.Execution
open DSL.ThreePool.Math (Triple getD solveY)

/-- For every gas budget and snapshot, reject or resume the actual
    continuation. Exhausting the budget at the revert site is exceptional. -/
def dispatch (j : State) (p : Process) (ret : Nat) (tail : List Nat)
    (paid : Nat) : Option Nat → Option Outcome
  | none => Gate.rejected j p (paid+5)
  | some y =>
    if p.env.gas < paid then some ⟨j,.exception,0,p.observations⟩
    else eval j (next p paid ⟨ret,y::tail,p.cpu.memory⟩ p.journal)

variable {p : Process} {pc start reject ret paid x z amp d : Nat} {xs tail : List Nat}
  {result : Option Nat} {m : Bytes} {b : Triple}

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

theorem evalD (ok : checkD (image p) pc start reject = true)
    (cpu : p.cpu = ⟨pc,b.x::b.y::b.z::amp::ret::tail,m⟩)
    (deny : Gate.Deny (image p) reject) (target : ret ∈ EVM.jumpdests (image p))
    (room : tail.length + 25 ≤ 1024) (fit : b.Fits) (wa : amp < EVM.modulus) (j : State) :
    eval j p = dispatch j p ret tail (gasD pc start reject b amp) (getD b amp) :=
  (runD ok target room fit wa).eval cpu deny j

theorem evalY (ok : checkY (image p) pc reject = true)
    (cpu : p.cpu = ⟨pc,x::z::amp::d::ret::tail,m⟩)
    (deny : Gate.Deny (image p) reject) (target : ret ∈ EVM.jumpdests (image p))
    (room : tail.length + 25 ≤ 1024)
    (wx : x < EVM.modulus) (wz : z < EVM.modulus) (wa : amp < EVM.modulus)
    (wd : d < EVM.modulus) (j : State) :
    eval j p = dispatch j p ret tail (gasY pc reject x z amp d) (solveY x z amp d) :=
  (runY ok target room wx wz wa wd).eval cpu deny j

end FormalEVM.ThreePool.Math
