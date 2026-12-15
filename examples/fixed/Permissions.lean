import FormalEVM.DSL.Fixed.Balances

open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Permissions (s, msg) {
  state balance : Nat[address]
  state limits : Nat[address, address]
  state total : Nat
  invariant sumsTo s.balance s.total

  event Transfer(indexed address, indexed address, uint256)
  event Approval(indexed address, indexed address, uint256)
  view allowance(owner : address, spender : address) : uint256 => s.limits owner spender
  view totalSupply() : uint256 => s.total
  view balanceOf(owner : address) : uint256 => s.balance owner

  external joinPool(n : uint256) =>
    update s { balance[msg.sender] += n, total += n }

  external leavePool(n : uint256) =>
    update s { balance[msg.sender] -= n, total -= n }
  external send(dst : address, n : uint256) : bool =>
    update s { balance[msg.sender] -= n, balance[dst] += n }

  external approve(spender : address, n : uint256) : bool =>
    update s { limits[msg.sender, spender] = n } emit Approval(msg.sender, spender, n)

  external transferFrom(owner : address, dst : address, n : uint256) : bool =>
    update s { balance[owner] -= n, balance[dst] += n, limits[owner, msg.sender] -= n unless max }
    emit Transfer(owner, dst, n)
}
