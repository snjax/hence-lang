import FormalEVM.DSL.Fixed.Balances
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  external transferFrom(address, address, uint256) : bool
}

contract TransferVault (s, msg) {
  state token, manager : address
  state total, reserve : Nat
  state balances : Nat[address]
  invariant sumsTo s.balances s.total
  event Moved(indexed address, indexed address, uint256)
  constructor(asset : address) => return { token := asset, manager := msg.sender }

  view balanceOf(owner : address) : uint256 => s.balances owner
  view admin() : address => s.manager

  external give(to : address, n : uint256) =>
    update s { balances[to] += n, balances[msg.sender] -= n }
      emit Moved(msg.sender, to, n)

  external handoff(next : address) => do
    require (msg.sender = s.manager)
    update s { manager = next }

  external mint(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { balances[msg.sender] += n, total += n }
}
