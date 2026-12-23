import Hence.World.ExecutionOps

namespace Hence.World.Execution

variable [H : EVM.Hash]

/-- A segment using a fixed amount of gas with no independent minimum.
    Gas failure carries the original checkpoint and observation history. -/
structure Straight (p : Process) (cost : Nat) (q : Process) : Prop where
  path : cost ≤ p.env.gas → Path p q
  low : p.env.gas < cost → ∀ entry, eval entry p = some ⟨entry,.exception,0,p.observations⟩
  gas : q.env.gas = p.env.gas - cost
  seen : q.observations = p.observations

namespace Straight
variable {p q r : Process} {cost more : Nat} {cpu : EVM.Frame} {j : State}

theorem trans (h : Straight p cost q) (k : Straight q more r) : Straight p (cost+more) r := by
  have gas := h.gas
  refine ⟨fun enough => (h.path (by omega)).trans (k.path (by omega)), ?_,
    by rw [k.gas,gas,Nat.sub_sub],k.seen.trans h.seen⟩
  intro short entry
  by_cases low : p.env.gas < cost
  · exact h.low low entry
  · rw [←h.seen]
    exact h.path (by omega) entry _ (k.low (by omega) entry)

theorem plain (path : EVM.Path (image p) (Pure.input p.env) p.cpu cost cpu) :
    Straight p cost (next p cost cpu p.journal) :=
  ⟨Path.pure path,pure_short path,rfl,rfl⟩

theorem single (h : step p = advance p cost 0 cpu j) (pos : 0 < cost)
    (width : cpu.stack.length ≤ 1024) : Straight p cost (next p cost cpu j) :=
  ⟨fun enough => Path.advance h pos enough (Nat.zero_le _) width, short h,rfl,rfl⟩

end Straight
end Hence.World.Execution
