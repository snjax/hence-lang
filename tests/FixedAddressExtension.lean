import FormalEVM.IR.Auto.Batch.AddressExtension
import FormalEVM.DSL.Fixed.Contract

namespace FixedAddressExtension
open FormalEVM DSL.Fixed DSL.Fixed.Concise IR.Auto.Batch

contract Old (s, _msg) {
  state manager : address
  state supply : Nat
  state shares : Nat[address]
  view total() : uint256 => s.supply
}

contract New (s, _msg) {
  state manager : address
  state supply : Nat
  state shares : Nat[address]
  view total() : uint256 => s.supply
  view balanceOf(owner : address) : uint256 => s.shares owner
}

#guard address_names Old.State == ["manager", "supply", "shares"]
#guard address_names New.State == address_names Old.State

def migrate (a : Old.State) := extend_address_record a to New.State
def restore (b : New.State) := project_address_record b to Old.State
example (a : Old.State) : restore (migrate a) = a := rfl
example (b : New.State) : migrate (restore b) = b := rfl
example (a : Old.State) : (address_prefix New.State) (migrate a) = (address_prefix Old.State) a := rfl
example (a : Old.State) : (address_field New.State) (migrate a) = (address_field Old.State) a := rfl

structure Defaults where
  build ::
  manager : Nat := 17
  supply : Nat := manager + 3
  shares : Nat → Nat := fun _ => 11
example (a : Defaults) :
    (extend_address_record a to Defaults) = Defaults.build a.manager a.supply a.shares := rfl
example (to : Old.State) : (project_address_record (migrate to) to Old.State) = to := rfl

structure OnlyBook where
  shares : Nat → Nat
#guard address_names OnlyBook == ["shares"]
example (a : OnlyBook) : (extend_address_record a to OnlyBook) = a := rfl

structure Empty where
structure Shifted where
  manager : Nat
  supply : Nat
  extra : Nat
  shares : Nat → Nat
structure Reordered where
  supply : Nat
  manager : Nat
  shares : Nat → Nat
structure Renamed where
  manager : Nat
  supply : Nat
  balances : Nat → Nat
structure BadScalar where
  manager : Bool
  supply : Nat
  shares : Nat → Nat
structure BadBook where
  manager : Nat
  supply : Nat
  shares : Nat → Nat → Nat
structure NotLast where
  manager : Nat
  shares : Nat → Nat
  supply : Nat
structure TwoBooks where
  manager : Nat
  supply : Nat → Nat
  shares : Nat → Nat
structure NoBook where
  manager : Nat
  supply : Nat
  shares : Nat

variable (a : Old.State) (b : Shifted) (c : Renamed) (d : BadScalar) (defaultValues : Defaults)

/-- error: the address book must retain the same scalar prefix length -/
#guard_msgs in
#check extend_address_record a to Shifted
/-- error: the address book must retain the same scalar prefix length -/
#guard_msgs in
#check project_address_record b to Old.State
/-- error: slot 0 must retain field manager, found supply -/
#guard_msgs in
#check extend_address_record a to Reordered
/-- error: slot 2 must retain field shares, found balances -/
#guard_msgs in
#check extend_address_record defaultValues to Renamed
/-- error: slot 2 must retain field balances, found shares -/
#guard_msgs in
#check project_address_record c to Defaults
/-- error: expected Nat or Nat[address] storage at manager -/
#guard_msgs in
#check project_address_record d to Old.State
/-- error: expected Nat or Nat[address] storage at shares -/
#guard_msgs in
#check extend_address_record a to BadBook
#guard address_names NotLast == ["manager", "shares", "supply"]
/-- error: expected only one Nat[address] field, found another at shares -/
#guard_msgs in
#check address_names TwoBooks
/-- error: missing Nat[address] field -/
#guard_msgs in
#check address_names NoBook
/-- error: missing Nat[address] field -/
#guard_msgs in
#check address_names Empty
/-- error: expected a structure -/
#guard_msgs in
#check address_names Nat

-- Both elaborate to Nat, but a change of declared type must be refused.
/-- error: slot 0 must retain the type of field manager -/
#guard_msgs in
#check extend_address_record a to Defaults

contract Padded (s, _msg) {
  state manager : address
  state supply : Nat
  state shares : Nat[address]
  reserve 2
  view total() : uint256 => s.supply
}

contract WithFees (s, _msg) {
  state manager : address
  state supply : Nat
  state shares : Nat[address]
  state fee, accrued : Nat
  view total() : uint256 => s.supply
}

contract WithOwner (s, _msg) {
  state manager : address
  state supply : Nat
  state shares : Nat[address]
  state owner : address
  reserve 1
  view total() : uint256 => s.supply
}

def upgrade (initial : Padded.State) := extend_address_record initial to WithFees.State
#guard address_reserved Padded.State == 2
#guard address_names Padded.State == ["manager", "supply", "shares", "", ""]
#guard address_reserved WithFees.State == 0
example (initial : Padded.State) : (upgrade initial).fee = 0 := rfl
example (initial : Padded.State) : (upgrade initial).accrued = 0 := rfl
example (initial : Padded.State) : (upgrade initial).shares = initial.shares := rfl
example (initial : Padded.State) : (project_address_record (upgrade initial) to Padded.State) = initial := rfl
example (initial : Padded.State) :
    (address_prefix Padded.State) initial = (address_prefix WithFees.State) (upgrade initial) := rfl

/-- error: the address book must retain the same scalar prefix length -/
#guard_msgs in
#check extend_address_record a to WithFees.State
/-- error: reserved slot for owner must become a Nat field -/
#guard_msgs in
example (initial : Padded.State) : WithOwner.State := extend_address_record initial to WithOwner.State
/-- error: a declared field cannot become a reserved slot -/
#guard_msgs in
example (later : WithFees.State) : Padded.State := extend_address_record later to Padded.State

end FixedAddressExtension
