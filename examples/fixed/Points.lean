import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Points (s, msg) {
  state supply : Nat
  state balances : Nat[address]
  invariant sumsTo s.balances s.supply

  event Transfer(indexed address, indexed address, uint256)

  constructor(initial : uint256) =>
    return { supply := initial, balances := singleBalance msg.sender initial }

  view totalSupply() : uint256 => s.supply
  view balanceOf(owner : address) : uint256 => s.balances owner

  external transfer(dst : address, n : uint256) : bool =>
    update s { balances[msg.sender] -= n, balances[dst] += n }
    emit Transfer(msg.sender, dst, n)
}
