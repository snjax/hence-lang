import FormalEVM.DSL.Fixed.Contract

open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Cash (s, msg) {
  state manager, liquid, locked : Nat
  invariant s.liquid + s.locked = 100
  invariant s.locked ≤ 50
  event Locked(indexed address, uint256)
  constructor(amount : uint256) => return {manager := msg.sender, liquid := amount}
  view manager() : address => pure s.manager
  external freeze(n : uint256) => do
    require (msg.sender = s.manager)
    update s { liquid -= n, locked += n } emit Locked(msg.sender,n)
}
contract Totals (s, _msg) {
  state paid, due : Nat
  external record(n : uint256) => update s { paid += n, due -= n }
}
example : Cash.init.init ⟨8,9,0⟩ [100] = .done ⟨8,100,0⟩ := rfl
example : Cash.invariant ⟨8,40,60⟩ = (40 + 60 = 100 ∧ 60 ≤ 50) := rfl
example : Cash.events = [⟨"Locked", [(.scalar .address, true), (.scalar .uint, false)]⟩] := rfl
example : Totals.init.init ⟨1,2,3⟩ [] = .done ⟨0,0⟩ := rfl
example : Totals.events = [] := rfl

/-- error: duplicate parameter or shadowed contract binding -/
#guard_msgs in
contract Wrong (s, msg) {
  state owner : Nat
  external claim(msg : address) => update s { owner = msg }
}

/-- error: duplicate parameter or shadowed contract binding -/
#guard_msgs in
contract Duplicate (s, msg) {
  state owner : Nat
  constructor(n : address, n : uint256) => return {owner := n}
}

