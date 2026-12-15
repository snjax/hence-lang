import FormalEVM.DSL.Fixed.Syntax

namespace Limits
open FormalEVM DSL.Fixed
open scoped DSL.Fixed

structure State where
  low : Nat
  high : Nat
  reserve : Nat := 0

def init : Constructor State :=
  creation (_msg) (lo : uint256, hi : uint256) => do
    require (hi ≠ 0)
    return { low := lo, high := hi }

def methods : List (Endpoint State) := api (s, _msg) {
  view ceiling() : uint256 => pure s.high
  view floor() : uint256 => pure s.low
  view unused() : uint256 => pure s.reserve
}

end Limits
