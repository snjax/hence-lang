import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Token (s, msg) {
  state supply : Nat
  state balances : Nat[address]
  state limits : Nat[address, address]
  invariant sumsTo s.balances s.supply

  event Transfer(indexed address, indexed address, uint256)
  event Approval(indexed address, indexed address, uint256)

  constructor(initial : uint256) =>
    return { supply := initial, balances := fun owner => if owner = msg.sender then initial else 0 }

  view totalSupply() : uint256 => s.supply
  view balanceOf(owner : address) : uint256 => s.balances owner
  view allowance(owner : address, spender : address) : uint256 => s.limits owner spender

  external transfer(dst : address, n : uint256) : bool =>
    update s { balances[msg.sender] -= n, balances[dst] += n }
    emit Transfer(msg.sender, dst, n)

  external approve(spender : address, n : uint256) : bool =>
    update s { limits[msg.sender, spender] = n }
    emit Approval(msg.sender, spender, n)

  external transferFrom(owner : address, dst : address, n : uint256) : bool =>
    update s { balances[owner] -= n, balances[dst] += n, limits[owner, msg.sender] -= n unless max }
    emit Transfer(owner, dst, n)
}
