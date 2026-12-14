import amm.Relations

namespace UniswapV1
open scoped AMM.Syntax
inductive Field | input | output | shares deriving DecidableEq
open Field
abbrev Pool := Field → Nat

-- Orient the reserves once, in the direction of the trade.
transition swap (dx dy : Nat) := effects { input += dx, output -= dy }

invariant product (p : Pool) (dx dy : Nat) :=
  dy ≤ p output ∧ p input * p output ≤ (p input + dx) * (p output - dy)

transition exactInput (p : Pool) (dx dy : Nat) :=
  let net := 997 * dx
  floorOf dy (net * p output) (1000 * p input + net) ∧ product p dx dy

-- Strict upper integer. V1 adds one even for an exact quotient.
transition exactOutput (p : Pool) (dx dy : Nat) :=
  dy < p output ∧ above dx (1000 * p input * dy) (997 * (p output - dy)) ∧ product p dx dy

transition provide (p : Pool) (eth tokens minted : Nat) :=
  above tokens (eth * p output) (p input) ∧ floorOf minted (eth * p shares) (p input)

transition redeem (p : Pool) (burned eth tokens : Nat) :=
  burned ≤ p shares ∧ floorOf eth (burned * p input) (p shares) ∧
  floorOf tokens (burned * p output) (p shares)

transition mint (eth tokens n : Nat) := effects { input += eth, output += tokens, shares += n }
transition burn (eth tokens n : Nat) := effects { input -= eth, output -= tokens, shares -= n }

structure Holder where
  owner : Fin (2^160)
  deriving DecidableEq

transition transfer (src dst : Holder) (n : Nat) := effects { src -= n, dst += n }
transition approve (owner spender : Holder) (n : Nat) := effects { (owner, spender) := n }
transition spend (owner spender : Holder) (n : Nat) := effects { (owner, spender) -= n }
end UniswapV1
