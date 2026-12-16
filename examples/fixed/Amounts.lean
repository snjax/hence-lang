import FormalEVM.DSL.Fixed.Arithmetic
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Amounts (s, _msg) {
  state base, rate : Nat
  constructor(x : uint256, y : uint256) => pure { base := x, rate := y }
  view total() : uint256 => checked (s.base + s.rate)
  view baseValue() : uint256 => s.base
  view left(a : uint256) : uint256 => do
    let v ← checked (s.base - a)
    return v
  view scaled(x : uint256, y : uint256) : uint256 => checked (x * s.rate / y)
  external setRate(rate : uint256) => update s { rate = rate }
}
