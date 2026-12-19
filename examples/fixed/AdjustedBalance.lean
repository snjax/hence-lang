import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Read
open Hence DSL.Fixed DSL.Fixed.Concise

contract AdjustedBalance (s, msg) {
  state token : address
  state cached : UInt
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
