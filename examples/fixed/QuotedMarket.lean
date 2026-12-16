import FormalEVM.DSL.Fixed.CheckedMax
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external transfer(address, uint256) : bool
  external transferFrom(address, address, uint256) : bool
}

contract QuotedMarket (s, msg) {
  state coinX, coinY : address
  constructor(token : address, other : address) => do
    require (token ≠ other)
    return { coinX := token, coinY := other }
  internal price(first, reserve, received) : Nat => do
    let net ← checked (received * 997)
    let dy ← checkedMax (dy ≤ reserve ∧ (first * 1000 + net) * (reserve - dy) ≥ first * 1000 * reserve)
    return dy
  internal quote(input, output, n) : Nat => do
    let first ← readFrom input Asset.balanceOf(msg.self)
    require (0 < first)
    let reserve ← readFrom output Asset.balanceOf(msg.self)
    price(first, reserve, n)
  internal exchange(input, output, n, minimum) => do
    let first ← readFrom input Asset.balanceOf(msg.self)
    require (0 < first)
    let reserve ← readFrom output Asset.balanceOf(msg.self)
    requireTrue input Asset.transferFrom(msg.sender, msg.self, n)
    let last ← readFrom input Asset.balanceOf(msg.self)
    let received ← checked (last - first)
    let dy ← price(first, reserve, received)
    require (0 < dy ∧ minimum ≤ dy)
    requireTrue output Asset.transfer(msg.sender, dy)
    unchanged s
  view quoteX(n : uint256) : uint256 => quote(s.coinX, s.coinY, n)
  view quoteY(n : uint256) : uint256 => quote(s.coinY, s.coinX, n)
  external sellX(n : uint256, minY : uint256) => exchange (s.coinX, s.coinY, n, minY)
  external sellY(n : uint256, minX : uint256) => exchange (s.coinY, s.coinX, n, minX)
}
