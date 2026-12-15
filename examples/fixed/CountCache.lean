import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract CountCache (s, _msg) {
  state saved, counter : Nat
  invariant s.counter < 2^160
  constructor(source : address) => return {counter := source}
  external refresh() => do
    let n ← readWord s.counter "count" []
    update s { saved = n }
  view cached() : uint256 => s.saved
}
