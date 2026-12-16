import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract RemoteQuotes (s, msg) {
  state token : address
  state reserve : Nat
  constructor(asset : address, reserve : uint256) => return { token := asset, reserve := reserve }

  view quoteIn(n : uint256) : uint256 => do
    require (0 < n)
    let y ← readWord s.token "balanceOf" [msg.self]
    require (0 < s.reserve ∧ 0 < y)
    let net ← checked (n * 997)
    let price ← checked (net * y / (s.reserve * 1000 + net))
    return price

  view quoteOut(n : uint256) : uint256 => do
    require (0 < n)
    let y ← readWord s.token "balanceOf" [msg.self]
    require (0 < s.reserve ∧ n < y)
    let price ← checked (s.reserve * n * 1000 / ((y - n) * 997) + 1)
    return price
}
