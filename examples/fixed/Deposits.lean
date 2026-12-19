import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  external transferFrom(address, address, uint256) : bool
}

contract Deposits (s, msg) {
  state token, total : UInt
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view deposited() : uint256 => s.total
  external deposit(amount : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, amount)
    update s { total += amount }
}
