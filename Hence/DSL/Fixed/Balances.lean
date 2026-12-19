import Hence.DSL.Fixed.Contract
import Hence.DSL.Semantics

namespace Hence.DSL.Fixed

/-- Give `owner` the entire opening balance. Every other account starts at zero. -/
abbrev singleBalance (owner amount : Nat) : Nat → Nat :=
  fun account => if account = owner then amount else 0

/-- Total over the complete support of an address-indexed field. No enumeration
or auxiliary counter is supplied by the contract author. -/
def sumsTo (balances : Nat → Nat) (total : Nat) : Prop :=
  FieldTotal (fun | .field _ owner => balances owner | _ => 0) "units" total ∧
    ∀ k, 2^160 ≤ k → balances k = 0

end Hence.DSL.Fixed
