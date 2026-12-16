import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
}

contract ReserveQuotes (s, msg) {
  state coinX, coinY : address
  let quoteIn := fun (input output n : Nat) => (do
    require (0 < n)
    let x ← readFrom input Asset.balanceOf(msg.self)
    require (0 < x)
    let y ← readFrom output Asset.balanceOf(msg.self)
    require (0 < y)
    let net ← checked (n * 997)
    let price ← checked (net * y / (x * 1000 + net))
    return price : Flow Nat)

  constructor(tokenX : address, tokenY : address) => return { coinX := tokenX, coinY := tokenY }
  view sellX(n : uint256) : uint256 => quoteIn s.coinX s.coinY n
  view sellY(n : uint256) : uint256 => quoteIn s.coinY s.coinX n
}
