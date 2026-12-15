import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Bounds (s, _msg) {
  state low, high : Nat
  invariant s.low * s.low ≤ s.high * s.high
  constructor(ceiling : uint256) => do
    require (ceiling ≠ 0)
    return { low := 1, high := ceiling }
  view floor() : uint256 => pure s.low
  external set(lo : uint256, hi : uint256) => do
    require (lo ≤ hi)
    update s { low = lo, high = hi }
  view ceiling() : uint256 => pure s.high
}
