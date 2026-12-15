import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract OracleCache (s, msg) {
  state token, cached : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.cached
  view live() : uint256 => readWord s.token "balanceOf" [msg.self]
  external sync() => do
    let amount ← readWord s.token "balanceOf" [msg.self]
    update s { cached = amount }
  view asset() : address => s.token
}
