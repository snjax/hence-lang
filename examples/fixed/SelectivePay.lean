import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Send
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract SelectivePay (s, msg) {
  state token, last : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  view asset() : address => s.token
  external split(first : address, second : address, a : uint256, b : uint256) => do
    transferFrom s.token msg.sender first a
    transferFrom s.token msg.sender second b
    update s { last = b }
}
