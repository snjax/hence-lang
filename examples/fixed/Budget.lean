import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Budget (s, msg) {
  state controller : address
  state total, available, reserved, paid : Nat
  invariant s.available + s.reserved + s.paid = s.total
  event Reserved(indexed address, uint256)

  constructor(amount : uint256) =>
    return {controller := msg.sender, total := amount, available := amount}

  view available() : uint256 => s.available
  view reserved() : uint256 => s.reserved
  view paid() : uint256 => s.paid

  external reserve(n : uint256) : bool => do
    require (msg.sender = s.controller)
    update s { available -= n, reserved += n } emit Reserved(msg.sender, n)
  external cancel(n : uint256) => do
    require (msg.sender = s.controller)
    update s { reserved -= n, available += n }
  external settle(n : uint256) : bool => do
    require (msg.sender = s.controller)
    update s { reserved -= n, paid += n }
}
