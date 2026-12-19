import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Send
open Hence DSL.Fixed DSL.Fixed.Concise

contract SelectivePay (s, msg) {
  state token, last : UInt
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  view asset() : address => s.token
  external split(first : address, second : address, a : uint256, b : uint256) => do
    transferFrom s.token msg.sender first a
    transferFrom s.token msg.sender second b
    update s { last = b }
}
