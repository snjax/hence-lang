import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
import FormalEVM.DSL.Fixed.Send
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Collection (s, msg) {
  state token, last : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  view balance() : uint256 => readWord s.token "balanceOf" [msg.self]
  external collect(n : uint256) => do
    transferFrom s.token msg.sender msg.self n
    update s { last = n }
}
