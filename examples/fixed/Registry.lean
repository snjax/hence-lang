import FormalEVM.DSL.Fixed.Syntax

namespace Registry
open FormalEVM DSL.Fixed
open scoped DSL.Fixed

structure State where
  manager : Nat
  primary : Nat
  secondary : Nat
  expiry : Nat

def init : Constructor State :=
  creation (msg) (assets : address[2]) => do
    require (assets[0] ≠ 0 ∧ assets[1] ≠ 0)
    let expiry ← DSL.Checked.add msg.time 86400
    return ⟨msg.sender, assets[0], assets[1], expiry⟩

def methods : List (Endpoint State) := api (s, _msg) {
  view manager() : address => pure s.manager
  view asset(i : uint256) : address => do
    require (i < 2)
    return if i == 0 then s.primary else s.secondary
  view expires() : uint256 => pure s.expiry
}

end Registry
