import FormalEVM.DSL.Fixed.Balances
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Coin {
  external transferFrom(address, address, uint256) : bool
}

contract LPTransfer (s, msg) {
  state first, second : address
  state issued : Nat
  state tickets : Nat[address]
  invariant sumsTo s.tickets s.issued

  constructor(x : address, y : address) => do
    require (x ≠ y)
    return { first := x, second := y }

  external initial(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < a ∧ 0 < b)
    requireTrue s.first Coin.transferFrom(msg.sender, msg.self, a)
    requireTrue s.second Coin.transferFrom(msg.sender, msg.self, b)
    update s { tickets[msg.sender] += a, issued += a }

  external transfer(dst : address, n : uint256) =>
    update s { tickets[msg.sender] -= n, tickets[dst] += n }
}
