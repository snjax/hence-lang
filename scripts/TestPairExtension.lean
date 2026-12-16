import FormalEVM.DSL.Fixed.Contract
import FormalEVM.IR.Auto.Batch.PairExtension

/-! Run with lake env lean --trust=0 scripts/TestPairExtension.lean. -/
namespace TestPairExtension
open FormalEVM DSL.Fixed DSL.Fixed.Concise

-- The table declarations can occur anywhere and in either order.
contract Earlier (s, _msg) {
  state permits : Nat[address, address]
  state asset : address
  state tickets : Nat[address]
  state issued : Nat
  view total() : uint256 => s.issued
}

contract Later (s, _msg) {
  state permits : Nat[address, address]
  state asset : address
  state tickets : Nat[address]
  state issued : Nat
  view total() : uint256 => s.issued
  view balance(owner : address) : uint256 => s.tickets owner
}

def migrate (a : Earlier.State) : Later.State := extend_pair_record a to Later.State
def projectBack (b : Later.State) : Earlier.State := project_pair_record b to Earlier.State

example : pair_names Earlier.State = ["permits", "asset", "tickets", "issued"] := rfl
example : pair_names Earlier.State = pair_names Later.State := rfl
example (a : Earlier.State) : (pair_prefix Later.State) (migrate a) = [a.asset, a.issued] := rfl
example (a : Earlier.State) : (pair_book Later.State) (migrate a) = a.tickets := rfl
example (a : Earlier.State) : (pair_field Later.State) (migrate a) = a.permits := rfl
example (a : Earlier.State) : projectBack (migrate a) = a := rfl
example (b : Later.State) : migrate (projectBack b) = b := rfl

structure Tables where
  holdings : Nat → Nat
  limits : Nat → Nat → Nat

example : pair_names Tables = ["holdings", "limits"] := rfl
example (a : Tables) : (extend_pair_record a to Tables) = a := rfl

structure Renamed where
  holdings : Nat → Nat
  permits : Nat → Nat → Nat

/-- error: slot 1 must retain field limits, found permits -/
#guard_msgs in
example (a : Tables) : Renamed := extend_pair_record a to Renamed

/-- error: slot 1 must retain field permits, found limits -/
#guard_msgs in
example (b : Renamed) : Tables := project_pair_record b to Tables

structure WrongArity where
  holdings : Nat → Nat → Nat
  limits : Nat → Nat

/-- error: slot 0 must retain the type of field holdings -/
#guard_msgs in
example (a : Tables) : WrongArity := extend_pair_record a to WrongArity

structure Swapped where
  permits : Nat → Nat → Nat
  issued : Nat
  tickets : Nat → Nat
  asset : Nat

/-- error: slot 1 must retain field asset, found issued -/
#guard_msgs in
example (a : Earlier.State) : Swapped := extend_pair_record a to Swapped

structure Moved where
  asset : Nat
  permits : Nat → Nat → Nat
  tickets : Nat → Nat
  issued : Nat

/-- error: slot 0 must retain field permits, found asset -/
#guard_msgs in
example (a : Earlier.State) : Moved := extend_pair_record a to Moved

structure Longer where
  holdings : Nat → Nat
  limits : Nat → Nat → Nat
  extra : Nat

/-- error: the pair layout must retain the same scalar prefix length -/
#guard_msgs in
example (a : Tables) : Longer := extend_pair_record a to Longer

structure Duplicate where
  holdings : Nat → Nat
  limits : Nat → Nat → Nat
  other : Nat → Nat → Nat

structure Single where
  holdings : Nat → Nat
  count : Nat

-- The single-table profile still has a strict and distinct domain.
example (a : Single) : (address_prefix Single) a = [a.count] := rfl
example (a : Single) : (address_field Single) a = a.holdings := rfl
#guard_msgs (drop info) in
#check_failure (address_prefix Tables)
#guard_msgs (drop info) in
#check_failure (pair_names Single)
#guard_msgs (drop info) in
#check_failure (pair_names Duplicate)

end TestPairExtension
