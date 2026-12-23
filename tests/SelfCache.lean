import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Read
open Hence DSL.Fixed DSL.Fixed.Concise

-- The constructor may receive this contract's own address. During either
-- write, only the immutable source may be read through a nested STATICCALL.
contract SelfCache (s, msg) {
  state peer, cached : UInt
  invariant s.peer < 2^160
  constructor(target : address) => return {peer := target}
  view source() : uint256 => s.peer
  view stored() : uint256 => s.cached
  external refresh() => do
    let value ← readWord s.peer "source" []
    update s { cached = value }
  external resync() => do
    let value ← readWord s.peer "stored" []
    update s { cached = value }
}
