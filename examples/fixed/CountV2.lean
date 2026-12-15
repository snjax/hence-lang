import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract CountV2 (s, _msg) {
  state total, checkpoint : Nat
  invariant s.checkpoint ≤ s.total
  view count() : uint256 => s.total
  external increase(n : uint256) => update s { total += n }
  external record() => update s { checkpoint = s.total }
  view last() : uint256 => s.checkpoint
}
