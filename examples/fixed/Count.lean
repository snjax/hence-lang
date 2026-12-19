import Hence.DSL.Fixed.Contract
open Hence DSL.Fixed DSL.Fixed.Concise

contract Count (s, _msg) {
  state total : UInt
  view count() : uint256 => s.total
  external increase(n : uint256) => update s { total += n }
}
