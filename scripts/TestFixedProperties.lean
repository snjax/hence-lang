import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Property
import FormalEVM.Automation.Solver

/-! Run with `lake env lean scripts/TestFixedProperties.lean`. -/
open FormalEVM DSL.Fixed DSL.Fixed.Concise

namespace TestFixedProperties

contract Vault (s, msg) {
  state manager, free, held, spent : Nat
  invariant s.free + s.held + s.spent = 1000
  event Spent(indexed address, uint256)
  constructor() => return {manager := msg.sender, free := 1000}
  view available() : uint256 => s.free
  external lock(n : uint256) => update s { free -= n, held += n }
  external release(n : uint256) => update s { held -= n, free += n }
  external spend(n : uint256) => do
    require (msg.sender = s.manager)
    update s { held -= n, spent += n } emit Spent(msg.sender, n)
}

def units (s : Vault.State) := s.free + s.held + s.spent
def live (s : Vault.State) := s.free + s.held
def spent (s : Vault.State) := s.spent

theorem conserved : Property.Claim Vault.invariant Vault.methods units .constant := by
  verify_fixed_property with [Vault.invariant, units] finish omega

theorem decreases : Property.Claim Vault.invariant Vault.methods live .nonincreasing := by
  verify_fixed_property with [Vault.invariant, live] finish omega

theorem increases : Property.Claim Vault.invariant Vault.methods spent .nondecreasing := by
  verify_fixed_property with [Vault.invariant, spent] finish (first | omega | fem_z3)

-- A late spend breaks both constancy and the reversed order.
#guard_msgs (drop info) in
#check_failure (show Property.Claim Vault.invariant Vault.methods live .constant from by
  verify_fixed_property with [Vault.invariant, live] finish omega)
#guard_msgs (drop info) in
#check_failure (show Property.Claim Vault.invariant Vault.methods live .nondecreasing from by
  verify_fixed_property with [Vault.invariant, live] finish omega)

contract Index (s, _msg) {
  state last : Nat
  view latest() : uint256 => s.last
  external set(n : uint256) => do
    require (s.last ≤ n)
    update s { last = n }
}

def unrestricted (_ : Index.State) := True

theorem guarded : Property.Claim unrestricted Index.methods Index.State.last .nondecreasing := by
  verify_fixed_property with [unrestricted] finish omega

-- A missed guard cannot be justified by the desired postcondition itself.
def capped (s : Index.State) := s.last ≤ 100
#guard_msgs (drop info) in
#check_failure (show Property.Claim capped Index.methods Index.State.last .nondecreasing from by
  verify_fixed_property with [capped] finish omega)

def doubled : List (Endpoint Index.State) := api (s, _msg) {
  external twice() => do
    let n ← DSL.Checked.mul s.last 2
    update s { last = n }
}

def halved : List (Endpoint Index.State) := api (s, _msg) {
  external half() => do
    let n ← DSL.Checked.div s.last 2
    update s { last = n }
}

theorem appended : Property.Claim unrestricted (Index.methods ++ doubled)
    Index.State.last .nondecreasing := by
  verify_fixed_property with [unrestricted] finish omega

theorem rounded : Property.Claim (fun _ => True) halved (fun s => s.last) .nonincreasing := by
  verify_fixed_property with [] finish omega

def reset : List (Endpoint Index.State) := api (s, _msg) {
  external reset() => update s { last = 0 }
}

#guard_msgs (drop info) in
#check_failure (show Property.Claim unrestricted (Index.methods ++ reset)
    Index.State.last .nondecreasing from by
  verify_fixed_property with [unrestricted] finish omega)

end TestFixedProperties
