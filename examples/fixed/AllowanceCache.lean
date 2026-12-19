import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Read
open Hence DSL.Fixed DSL.Fixed.Concise

contract AllowanceCache (s, msg) {
  state token, cached : UInt
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.cached
  view live() : uint256 => readWord s.token "allowance" [msg.sender, msg.self]
  external sync() => do
    let amount ← readWord s.token "allowance" [msg.sender, msg.self]
    update s { cached = amount }
}
