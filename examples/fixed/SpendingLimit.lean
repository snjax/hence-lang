import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract SpendingLimit (s, msg) {
  state available, spent, total : Nat
  invariant s.available + s.spent = s.total
  error Insufficient(address, uint256, uint256)
  error AboveLimit(uint256)
  error Zero()

  constructor(amount : uint256) => return {available := amount, total := amount}

  view remaining() : uint256 => s.available
  external spend(n : uint256) => do
    require (0 < n) else Zero()
    require (n ≤ s.available) else Insufficient(msg.sender, s.available, n)
    require (n ≤ 10) else AboveLimit(n)
    update s { available -= n, spent = ? }
}
