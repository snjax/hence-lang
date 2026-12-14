import FormalEVM.World.ExactPath
import FormalEVM.World.Straight

/-! Fixed-cost segments without journal writes. Transport equality to the
    continuation, including interpreter absence after the segment. -/
namespace FormalEVM.World.Execution

def Segment.after (p : Process) (cost : Nat) (b : EVM.Frame) := next p cost b p.journal

structure Segment (p : Process) (cost : Nat) (b : EVM.Frame) : Prop where
  paid : cost ≤ p.env.gas → ∀ j, eval j p = eval j (Segment.after p cost b)
  low : p.env.gas < cost → ∀ j, eval j p = some ⟨j,.exception,0,p.observations⟩

namespace Segment
variable {p : Process} {cost more : Nat} {b c : EVM.Frame}

theorem trans (h : Segment p cost b) (k : Segment (after p cost b) more c) :
    Segment p (cost+more) c := by
  constructor
  · intro ok j
    have rem : more ≤ p.env.gas - cost := by omega
    rw [h.paid (by omega),k.paid rem]
    simp only [after,next,Nat.sub_sub]
  · intro bad j
    by_cases low : p.env.gas < cost
    · exact h.low low j
    · exact (h.paid (by omega) j).trans (k.low (show p.env.gas - cost < more by omega) j)

theorem plain (path : EVM.Path (image p) (Pure.input p.env) p.cpu cost b) :
    Segment p cost b := ⟨eval_pure path,pure_short path⟩

theorem single (h : step p = advance p cost 0 b p.journal)
    (pos : 0 < cost) (width : b.stack.length ≤ 1024) : Segment p cost b :=
  ⟨fun enough => eval_advance h pos enough (Nat.zero_le _) width,short h⟩

theorem straight (h : Segment p cost b) : Straight p cost (after p cost b) :=
  ⟨fun ok j _ tail => (h.paid ok j).trans tail,h.low,rfl,rfl⟩

theorem halt (h : Segment p cost b) {rev raw}
    (terminate : EVM.step (image p) (Pure.input p.env) b = .halt 0 rev raw)
    (j : State) :
    eval j p = if p.env.gas < cost then some ⟨j,.exception,0,p.observations⟩
      else some (close j p (if rev then .reverted raw else .returned raw) (p.env.gas-cost)) := by
  split
  · exact h.low (by assumption) j
  next ok =>
    rw [h.paid (Nat.le_of_not_lt ok)]
    exact Execution.halt (halt_pure terminate (Nat.zero_le _)) j

end Segment
end FormalEVM.World.Execution
