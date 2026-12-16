/- Compiler regression for a read-only caller cell between requests. Not an example for deployment. -/
import FormalEVM.DSL.Fixed.Balances
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer
interface Coin {
  view balanceOf(address) : uint256
  external transfer(address, uint256) : bool
  external transferFrom(address, address, uint256) : bool
}
contract ReceiptGate (s, msg) {
  state token : address
  state issued : Nat
  state receipts : Nat[address]
  invariant sumsTo s.receipts s.issued
  constructor(asset : address) => return { token := asset }
  external enter(n : uint256) => do
    requireTrue s.token Coin.transferFrom(msg.sender, msg.self, n)
    update s { receipts[msg.sender] += n, issued += n }
  external claim(n : uint256) => do
    let x ← readFrom s.token Coin.balanceOf(msg.self)
    require (x ≥ n ∧ n ≤ s.receipts msg.sender)
    requireTrue s.token Coin.transfer(msg.sender, n)
    unchanged s
}
