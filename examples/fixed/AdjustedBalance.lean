import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract AdjustedBalance (s, msg) {
  state token : address
  state cached : Nat
  constructor(asset : address) => return {token := asset}
  view adjusted(owner : address, n : uint256) : uint256 => do
    require (0 < n)
    let value ← readWord s.token "balanceOf" [owner]
    let result ← checked (value + n)
    return result
  view live() : uint256 => readWord s.token "balanceOf" [msg.self]
  external sync() => do
    let value ← readWord s.token "balanceOf" [msg.self]
    update s { cached = value }
}
