import FormalEVM.DSL.Fixed.Balances
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  external transfer(address, uint256) : bool
  external transferFrom(address, address, uint256) : bool
}

/- One unit of credit for each unit of the pinned token. No yield or fees. -/
contract AssetVault (s, msg) {
  state token : address
  state total : Nat
  state balances : Nat[address]
  invariant sumsTo s.balances s.total

  constructor(asset : address) => return { token := asset }

  view balanceOf(owner : address) : uint256 => s.balances owner
  view totalSupply() : uint256 => s.total

  external mint(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { balances[msg.sender] += n, total += n }

  external burn(n : uint256) => do
    require (n ≤ s.balances msg.sender)
    requireTrue s.token Asset.transfer(msg.sender, n)
    update s { balances[msg.sender] -= n, total -= n }
}
