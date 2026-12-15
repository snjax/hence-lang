import FormalEVM.DSL.Fixed.Syntax

namespace Settings
open FormalEVM DSL.Fixed
open scoped DSL.Fixed

structure State where
  manager : Nat
  low : Nat := 0
  high : Nat

invariant (s) := s.low ≤ s.high

def changed : Event := ⟨"Updated", [(.scalar .address, true), (.scalar .uint, false)]⟩
def events := [changed]

def init : Constructor State :=
  creation (msg) (ceiling : uint256) => do
    require (ceiling ≠ 0)
    return {manager := msg.sender, high := ceiling}

def methods : List (Endpoint State) := api (s, msg) {
  view manager() : address => pure s.manager
  external configure(who : address, n : uint256) => do
    require (msg.sender = s.manager ∧ s.low ≤ n)
    pure {state := {s with manager := who, high := n}, logs := [⟨changed,[who,n]⟩]}
  view floor() : uint256 => pure s.low
  external setFloor(n : uint256) => do
    require (msg.sender = s.manager ∧ n ≤ s.high)
    pure {state := {s with low := n}}
  view ceiling() : uint256 => pure s.high
}

end Settings
