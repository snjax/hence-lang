import Curve3Pool

namespace Proof.Curve
open Curve3Pool Curve3Pool.Field
open scoped AMM.Syntax

-- All reserve coordinates use 18 decimals. Both points share D.
invariant accurate (y : Nat) (r : ℝ) := |(y : ℝ) - r| ≤ 4 + |r| / 10^18
invariant point (ann x y z d : Nat) :=
  ∃ r : ℝ, 0 ≤ r ∧ Curve.residual ann x z d r = 0 ∧ accurate y r

structure Request where
  i : Coin
  j : Coin
  received : Nat
  ann : Nat
  fee : Nat
  adminFee : Nat
  minimum : Nat

transition price (p : Pool) (q : Request) (d v gross : Nat) :=
  let x := normalized p q.i
  let y := normalized p q.j
  let z := normalized p ⟨(3-q.i.val-q.j.val)%3, Nat.mod_lt _ (by decide)⟩
  q.i ≠ q.j ∧ d > 0 ∧ point q.ann x y z d ∧
  point q.ann (x + q.received * unit q.i) v z d ∧ gross + v + 1 = y

transition quote (p : Pool) (q : Request) (amount : Nat) :=
  ∃ d v gross, price p q d v gross ∧ get_dy gross q.fee (unit q.j) amount

transition fill (p : Pool) (q : Request) (amount : Nat) (result : Pool) :=
  q.minimum ≤ amount ∧
  ∃ d v gross admin, price p q d v gross ∧
    fees gross q.fee q.adminFee (unit q.j) amount admin ∧
    Protocol.Equations (exchange q.i q.j q.received amount admin) p result ∧
    result shares = p shares ∧ 0 < result (reserve q.j)
end Proof.Curve
