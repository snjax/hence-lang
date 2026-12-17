import FormalEVM.World.Gate

/-! Metered continuations for checked paths. Their cost and outcomes do not
    depend on the arithmetic chosen by their caller. -/
namespace FormalEVM.Market
namespace Exact
open World World.Execution

def low (j : State) (p : Process) (gas : Nat) (k : Option Outcome) : Option Outcome :=
  if p.env.gas < gas then some ⟨j,.exception,0,p.observations⟩ else k

variable {p q : Process} {gas : Nat} {j : State} {out : Option Outcome}

theorem adv (path : Gate.Linear p gas q) (next : eval j q = out) :
    eval j p = low j p gas out := by
  unfold low
  split
  · exact path.low (by assumption) j
  · exact (path.paid (Nat.le_of_not_lt (by assumption)) j).trans next

theorem bind {a : Option Outcome} {f g : Outcome → Option Outcome}
    (h : ∀ x, a = some x → f x = g x) : a.bind f = a.bind g := by
  cases a with
  | none => rfl
  | some x => exact h x rfl

end Exact
end FormalEVM.Market
