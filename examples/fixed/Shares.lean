import FormalEVM.DSL.Fixed.Balances

open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Shares (s, msg) {
  state balance : Nat[address]
  state total : Nat
  invariant sumsTo s.balance s.total

  view totalSupply() : uint256 => s.total
  view balanceOf(owner : address) : uint256 => s.balance owner

  external joinPool(n : uint256) =>
    update s { balance[msg.sender] += n, total += n }

  external leavePool(n : uint256) =>
    update s { balance[msg.sender] -= n, total -= n }
  external send(dst : address, n : uint256) =>
    update s { balance[msg.sender] -= n, balance[dst] += n }
}
