import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Clearing {
  external settle(address, uint256) : bool
}

contract Settlement (s, msg) {
  state service, last : UInt
  invariant s.service < 2^160
  constructor(target : address) => return {service := target}
  view settled() : uint256 => s.last
  external record(n : uint256) => do
    requireTrue s.service Clearing.settle(msg.sender, n)
    update s { last = n }
}
