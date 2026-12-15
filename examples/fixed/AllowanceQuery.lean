import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract AllowanceQuery (s, msg) {
  state token, cached : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.cached
  view live(owner : address, spender : address) : uint256 => readWord s.token "allowance" [owner, spender]
  external sync(owner : address) => do
    let amount ← readWord s.token "allowance" [owner, msg.self]
    update s { cached = amount }
}
