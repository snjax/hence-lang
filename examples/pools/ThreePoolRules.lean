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

/-- A completed or ongoing ramp always stays inside its target interval. -/
def noOvershoot : Prop :=
  ∀ initial target start finish now a,
    ramp initial target start finish now = some a →
    min initial target ≤ a ∧ a ≤ max initial target

/-- Later reads of the same ramp progress towards its target. -/
def monotoneRamp : Prop :=
  ∀ initial target start finish t u a b,
    t ≤ u →
    ramp initial target start finish t = some a →
    ramp initial target start finish u = some b →
    (initial ≤ target → a ≤ b) ∧ (target ≤ initial → b ≤ a)

end ThreePoolRules
