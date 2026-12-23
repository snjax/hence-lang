import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

-- Point the receiver at this contract. The selector is independent of the
-- result type. The peer expects a strict bool and the getter returns a word,
-- so 1, 0 and 2 test true, false and malformed replies from the same bytecode.
interface Receiver {
  external confirmation() : bool
}

contract SelfPublish (s, msg) {
  state service, answer : UInt
  invariant s.service < 2^160
  constructor(target : address) => return {service := target}
  view confirmation() : uint256 => s.answer
  external publish(n : uint256) => do
    requireTrue s.service Receiver.confirmation()
    update s { answer = n }
}
