import Hence.DSL.Fixed.CheckedMath
import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external transfer(address, uint256) : bool
  external transferFrom(address, address, uint256) : bool
}

contract MeasuredSwap (s, msg) {
  state asset, output : address
  state credited : UInt
  constructor(token : address, other : address) => return { asset := token, output := other }
  view current() : uint256 => s.credited
  external exchange(n : uint256, minimum : uint256) => do
    let first ← readFrom s.asset Asset.balanceOf(msg.self)
    requireTrue s.asset Asset.transferFrom(msg.sender, msg.self, n)
    let last ← readFrom s.asset Asset.balanceOf(msg.self)
    let received ← checked (last - first)
    require (minimum ≤ received)
    requireTrue s.output Asset.transfer(msg.sender, received)
    update s { credited += received }
}
