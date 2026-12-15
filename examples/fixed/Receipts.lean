import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external transferFrom(address, address, uint256) : bool
}

contract Receipts (s, msg) {
  state asset : address
  state opening, closing : Nat
  constructor(token : address) => return { asset := token }
  view prior() : uint256 => s.opening
  view current() : uint256 => s.closing
  external deposit(n : uint256) => do
    let first ← readFrom s.asset Asset.balanceOf(msg.self)
    requireTrue s.asset Asset.transferFrom(msg.sender, msg.self, n)
    let last ← readFrom s.asset Asset.balanceOf(msg.self)
    update s { opening = first, closing = last }
}
