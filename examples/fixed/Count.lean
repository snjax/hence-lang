import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Count (s, _msg) {
  state total : Nat
  view count() : uint256 => pure s.total
  external increase(n : uint256) => update s { total += n }
}
