import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Send
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Treasury (s, msg) {
  state token, manager, last : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset, manager := msg.sender}
  view stored() : uint256 => s.last
  external fund(n : uint256) => do
    transferFrom s.token msg.sender msg.self n
    update s { last = n }
  external withdraw(n : uint256) => do
    require (msg.sender = s.manager)
    transfer s.token msg.sender n
    unchanged s
  external pay(dst : address, n : uint256) => do
    require (msg.sender = s.manager)
    transfer s.token dst n
    unchanged s
}
