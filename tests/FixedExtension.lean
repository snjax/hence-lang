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

end FixedExtension
