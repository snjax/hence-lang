import FormalEVM.IR.Auto.Batch.Extension
import FormalEVM.DSL.Fixed.Contract

namespace FixedExtension
open FormalEVM DSL.Fixed DSL.Fixed.Concise IR.Auto.Batch

contract Old (s, _msg) {
  state manager, cash : Nat
  view available() : uint256 => s.cash
}

contract New (s, _msg) {
  state manager, cash, debt : Nat
  view available() : uint256 => s.cash
}

#guard field_names Old.State == ["manager", "cash"]
#guard field_names New.State == ["manager", "cash", "debt"]

def migrate (a : Old.State) : New.State := extend_record a to New.State
example (a : Old.State) :
    (flat_slots New.State) (migrate a) = (flat_slots Old.State) a ++ [0] := rfl

-- Both defaults, including the one depending on the input, must be ignored.
structure Extra where
  build ::
  manager : Nat
  cash : Nat
  debt : Nat := 5
  accrued : Nat := cash + 3

example (a : Old.State) :
    (extend_record a to Extra) = Extra.build a.manager a.cash 0 0 := rfl
example (a : Old.State) :
    (extend_record (migrate a) to Extra) = (extend_record a to Extra) := rfl
example (to : Extra) : (extend_record to to Extra) = to := rfl

structure Reordered where
  cash : Nat
  manager : Nat

structure Renamed where
  manager : Nat
  balance : Nat

structure Bad where
  manager : Nat
  cash : Nat
  active : Bool

structure Nested where
  payload : Old.State

variable (a : Old.State) (b : New.State) (x : Bad)

/-- error: migration would drop storage fields -/
#guard_msgs in
#check extend_record b to Old.State
/-- error: slot 0 must retain field manager, found cash -/
#guard_msgs in
#check extend_record a to Reordered
/-- error: slot 1 must retain field cash, found balance -/
#guard_msgs in
#check extend_record a to Renamed
/-- error: expected Nat storage at active -/
#guard_msgs in
#check extend_record a to Bad
/-- error: expected Nat storage at active -/
#guard_msgs in
#check extend_record x to New.State
/-- error: expected Nat storage at payload -/
#guard_msgs in
#check field_names Nested
/-- error: expected a structure -/
#guard_msgs in
#check field_names Nat

-- A DSL address and Nat use the same Lean carrier. Even a widening from
-- address to Nat must not silently change an existing declaration.
contract Addressed (s, _msg) {
  state manager : address
  state cash : Nat
  view available() : uint256 => s.cash
}

contract AddressedV2 (s, _msg) {
  state manager : address
  state cash, debt : Nat
  state next : address
  view available() : uint256 => s.cash
}

def addFields (a : Addressed.State) := extend_record a to AddressedV2.State
example (a : Addressed.State) : (flat_slots AddressedV2.State) (addFields a) =
    [a.manager, a.cash, 0, 0] := rfl
example (a : Addressed.State) : (project_record (addFields a) to Addressed.State) = a := rfl

/-- error: slot 0 must retain the type of field manager -/
#guard_msgs in
example (s : Addressed.State) : New.State := extend_record s to New.State
/-- error: slot 0 must retain the type of field manager -/
#guard_msgs in
example (s : New.State) : Addressed.State := project_record s to Addressed.State
/-- error: slot 0 must retain the type of field manager -/
#guard_msgs in
example (s : Old.State) : AddressedV2.State := extend_record s to AddressedV2.State

end FixedExtension
