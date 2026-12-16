import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract FixedCredits (s, msg) {
  state precision : Nat
  state issued : Nat
  state holdings : Nat[address]
  state permissions : Nat[address, address]
  invariant sumsTo s.holdings s.issued
  invariant s.precision = 18

  event Transfer(indexed address, indexed address, uint256)
  event Approval(indexed address, indexed address, uint256)

  constructor(initial : uint256) =>
    return { precision := 18, issued := initial, holdings := singleBalance msg.sender initial }

  view balanceOf(owner : address) : uint256 => s.holdings owner
  view totalSupply() : uint256 => s.issued
  view allowance(owner : address, spender : address) : uint256 => s.permissions owner spender

  external transferFrom(owner : address, dst : address, n : uint256) : bool =>
    update s { holdings[owner] -= n, holdings[dst] += n, permissions[owner, msg.sender] -= n unless max }
    emit Transfer(owner, dst, n)

  external approve(spender : address, n : uint256) : bool =>
    update s { permissions[msg.sender, spender] = n }
    emit Approval(msg.sender, spender, n)

  external transfer(dst : address, n : uint256) : bool =>
    update s { holdings[msg.sender] -= n, holdings[dst] += n }
    emit Transfer(msg.sender, dst, n)
}
