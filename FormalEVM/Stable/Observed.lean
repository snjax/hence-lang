import FormalEVM.Stable.Flow

namespace FormalEVM.Stable
open World World.Execution
set_option maxRecDepth 14000

/-- A successful record pins the actual offered gas, calldata, caller,
    target, result and return gas to the certified child. -/
def Transfer.Record (t : Transfer) (k : Token.Scope) (s : DSL.State)
    (cost : Nat) (p q : Process) (o : Observation) : Prop :=
  let w := V1.spend p cost
  ∃ out, t.site.Result k s w out ∧ out.exit.success = true ∧ q = t.after w out ∧
    o = t.site.observation w out

theorem Batch.One.observed {t : Transfer} {k : Token.Scope} {s : DSL.State} {cost : Nat}
    {p q r : Process} (h : Batch.One t k s p q r cost) :
    ∃ o, t.Record k s cost q r o ∧ r.observations = q.observations ++ [o] := by
  obtain ⟨out,result,yes,actual⟩ := h.actual
  refine ⟨_,⟨out,result,yes,actual,rfl⟩,?_⟩
  rw [actual]
  exact result.observations

end FormalEVM.Stable
