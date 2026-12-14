import amm.Relations
import Surface

namespace Curve3Pool
open scoped AMM.Syntax
abbrev Coin := Fin 3
inductive Field | reserve (i : Coin) | shares deriving DecidableEq
open Curve3Pool.Field
abbrev Pool := Field → Nat
def unit (i : Coin) := if i = 0 then 1 else Curve.scale
def normalized (p : Pool) (i : Coin) := p (reserve i) * unit i

-- Normalize both the pre-trade reserves and the virtual reserves before fees.
-- Keep both points on one surface. Only the output coordinate is approximate.
invariant surface (ann x y z d : Nat) (ε : Tolerance) :=
  ∃ r : ℝ, 0 ≤ r ∧ Curve.residual ann x z d r = 0 ∧ ε.accepts y r

transition trade (ann x y z u v w d : Nat) (ε : Tolerance) :=
  surface ann x y z d ε ∧ surface ann u v w d ε ∧ v + 1 ≤ y

transition exchange (i j : Coin) (received paid admin : Nat) :=
  effects { (reserve i) += received, (reserve j) -= paid + admin }

transition fees (gross fee adminFee scale paid admin : Nat) :=
  let charge := fee * gross / Curve.feeBase
  fee ≤ Curve.feeBase ∧ adminFee ≤ Curve.feeBase ∧
  floorOf paid (gross - charge) scale ∧
  floorOf admin (adminFee * charge / Curve.feeBase) scale

-- The historical view first rounds to the token's own unit.
transition get_dy (gross fee scale quote : Nat) :=
  let amount := gross / scale
  quote + fee * amount / Curve.feeBase = amount
end Curve3Pool
