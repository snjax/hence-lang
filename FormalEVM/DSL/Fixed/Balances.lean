import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Semantics

namespace FormalEVM.DSL.Fixed

/-- Total over the complete support of an address-indexed field. No enumeration
or auxiliary counter is supplied by the contract author. -/
def sumsTo (balances : Nat → Nat) (total : Nat) : Prop :=
  FieldTotal (fun | .field _ owner => balances owner | _ => 0) "units" total ∧
    ∀ k, 2^160 ≤ k → balances k = 0

end FormalEVM.DSL.Fixed
