import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Counter {
  view count() : uint256
}

interface Asset {
  view balanceOf(address) : uint256
  external transferFrom(address, address, uint256) : bool
}

contract Portfolio (s, msg) {
  state counter, token : address
  state last : UInt
  constructor(source : address, asset : address) => return { counter := source, token := asset }
  view index() : uint256 => readFrom s.counter Counter.count()
  view cash() : uint256 => readFrom s.token Asset.balanceOf(msg.self)
  external deposit(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { last = n }
}
