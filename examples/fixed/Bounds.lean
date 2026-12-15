import FormalEVM.DSL.Fixed.Syntax

namespace Bounds
open FormalEVM DSL.Fixed
open scoped DSL.Fixed

structure State where
  low : Nat := 0
  high : Nat := 0

invariant (s) := s.low * s.low ≤ s.high * s.high

def init : Constructor State :=
  creation (_msg) () => pure {}

def methods : List (Endpoint State) := api (s, _msg) {
  view floor() : uint256 => pure s.low
  external set(lo : uint256, hi : uint256) => do
    require (lo ≤ hi)
    pure {state := ⟨lo, hi⟩}
  view ceiling() : uint256 => pure s.high
}

end Bounds

