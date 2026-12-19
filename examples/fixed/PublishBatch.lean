import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Receiver {
  external record(uint256) : bool
}

contract PublishBatch (s, msg) {
  state service, last : UInt
  invariant s.service = 1024
  constructor() => return {service := 1024}
  view serviceAddress() : address => s.service
  view settled() : uint256 => s.last
  external recordBoth(a : uint256, b : uint256) => do
    requireTrue s.service Receiver.record(a)
    requireTrue s.service Receiver.record(b)
    update s { last = b }
}
