import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Observer {
  external accept(uint256, uint256) : bool
}

contract PublishPair (s, msg) {
  state observer, x, y : Nat
  invariant s.observer < 2^160
  constructor(target : address) => return {observer := target}
  view left() : uint256 => s.x
  view right() : uint256 => s.y
  external publish(a : uint256, b : uint256) => do
    requireTrue s.observer Observer.accept(a, b)
    update s { x = a, y = b }
  external reverse(a : uint256, b : uint256) => do
    requireTrue s.observer Observer.accept(b, a)
    update s { x = b, y = a }
}
