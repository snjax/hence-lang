import FormalEVM.IR.Auto.Steps
import FormalEVM.IR.Region.Steps

namespace FormalEVM.IR.Auto
open EVM

/-- Use the generic opcode equations in Region.Steps. The equation fixes
    the successor stack and cost, even when the operands are symbolic.
    Check the proposed normal form so subsequent arithmetic rewrites
    see the original reads after any number of touches. -/
theorem instruction {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
    {cap g : Nat} {f : EVM.Frame} (p : Reached c i e s cap f t)
    (next : Nat) (xs : List Nat)
    (step : Storage.step c i e f t = .next g 0 ⟨next,xs,[]⟩ t)
    (limit : 0 < g ∧ xs.length ≤ 1024) : Reached c i e s (cap+g) ⟨next,xs,[]⟩ t :=
  p.fixed (Storage.one step limit)

/-- The rollback arm already validated the JUMPDEST during dispatch. -/
theorem rejectDestination {c : Bytes} {pc : Nat} (ok : Region.reject c pc = true) :
    pc ∈ jumpdests c :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

end FormalEVM.IR.Auto
