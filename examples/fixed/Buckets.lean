import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Buckets (s, msg) {
  state manager, left, right, reserve : Nat
  invariant s.left + s.right + s.reserve = 1000000
  event Updated(indexed address, uint256)
  constructor() => return {manager := msg.sender, left := 1000000}
  view manager() : address => pure s.manager
  external rotateLeft() => do
    require (s.manager = msg.sender)
    update s { left = s.right, right = s.reserve, reserve = s.left }
  external appoint(next : address) => do
    require (s.manager = msg.sender)
    update s { manager = next } emit Updated(next, s.right)
  view available() : uint256 => pure s.left
  external rotateRight() => do
    require (msg.sender = s.manager)
    update s { left = s.reserve, right = s.left, reserve = s.right } emit Updated(msg.sender, s.right)
  external move(amount : uint256) => do
    require (msg.sender = s.manager)
    let debit ← DSL.Checked.sub s.left amount
    let credit ← DSL.Checked.add s.right amount
    update s { left = debit, right = credit } emit Updated(msg.sender, credit)
  view pending() : uint256 => pure s.right
}
