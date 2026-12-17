import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Credits (s, msg) {
  state issuer : address
  state supply : Nat
  state balances : Nat[address]
  invariant sumsTo s.balances s.supply
  event Burn(indexed address, uint256)
  event Issue(indexed address, uint256)
  error Unauthorized(address)
  error Occupied(address, uint256)
  error Insufficient(address, uint256, uint256)

  constructor(initial : uint256) =>
    return { supply := initial, issuer := msg.sender, balances := singleBalance msg.sender initial }

  view totalSupply() : uint256 => s.supply
  view balanceOf(owner : address) : uint256 => s.balances owner

  external issue(owner : address, n : uint256) => do
    require (msg.sender = s.issuer) else Unauthorized(msg.sender)
    require (s.balances owner = 0) else Occupied(owner, s.balances owner)
    update s { balances[owner] += n, supply = ? }
    emit Issue(owner, n)

  external burn(n : uint256) => do
    require (n ≤ s.balances msg.sender) else Insufficient(msg.sender, s.balances msg.sender, n)
    update s { balances[msg.sender] -= n, supply = ? }
    emit Burn(msg.sender, n)
}
