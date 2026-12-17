import FormalEVM.DSL.ThreePool.Math

namespace ThreePoolRules
open FormalEVM.DSL.ThreePool.Math

/-- The same amount actually arrived in the pool. Both calculations succeeded. -/
def quoteBound : Prop :=
  ∀ (b : Triple) (amp fee admin i j received quote paid reserved : Nat),
    fee ≤ feeDenominator →
    getDy b amp fee i j received = some quote →
    exchange b amp fee admin i j received = some (paid, reserved) →
    paid ≤ quote ∧ quote ≤ paid + 1

end ThreePoolRules
