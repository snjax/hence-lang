import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external transferFrom(address, address, uint256) : bool
}

contract Collection (s, msg) {
  state token, last : UInt
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  view balance() : uint256 => readFrom s.token Asset.balanceOf(msg.self)
  external collect(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { last = n }
}
