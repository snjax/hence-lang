import FormalEVM.DSL.Checked

namespace FormalEVM.DSL.Fixed

/-- Explicit opt-in: the maximum uint256 allowance authorizes the payment
without consuming the allowance. All other amounts use ordinary checked subtraction. -/
def finiteDebit (available amount : Nat) : Nat :=
  if available = 2^256 - 1 then 0 else amount

/-- Move units within one book. The recipient sees the result of the debit,
so a self-payment checks solvency even though it leaves the balance intact.
Failure is atomic and neither the supply nor other fields are arguments. -/
def transferUnits (funds : Nat → Nat) (sender to n : Nat) : Option (Nat → Nat) := do
  let paid ← Checked.sub (funds sender) n
  let debited := fun k => if k = sender then paid else funds k
  let credited ← Checked.add (debited to) n
  return fun k => if k = to then credited else debited k

end FormalEVM.DSL.Fixed
