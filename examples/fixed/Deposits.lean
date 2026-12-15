import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  external transferFrom(address, address, uint256) : bool
}

contract Deposits (s, msg) {
  state token, total : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view deposited() : uint256 => s.total
  external deposit(amount : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, amount)
    update s { total += amount }
}
