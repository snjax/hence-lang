import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Read
open Hence DSL.Fixed DSL.Fixed.Concise

contract CountCache (s, _msg) {
  state saved, counter : UInt
  invariant s.counter < 2^160
  constructor(source : address) => return {counter := source}
  external refresh() => do
    let n ← readWord s.counter "count" []
    update s { saved = n }
  view cached() : uint256 => s.saved
}
