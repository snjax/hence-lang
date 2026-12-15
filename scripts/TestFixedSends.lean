import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
import FormalEVM.DSL.Fixed.Sends

open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer
namespace TestFixedSends

interface Asset {
  external transferFrom(address, address, uint256) : bool
  external transfer(address, uint256) : bool
}

contract Convert (s, msg) {
  state input, output : address
  state available : Nat
  external trade(amount : uint256) => do
    requireTrue s.input Asset.transferFrom(msg.sender, msg.self, amount)
    requireTrue s.output Asset.transfer(msg.sender, amount)
    update s { available -= amount }
}

def expected := fixed_sends Convert.State using Convert.methods "trade" from
  "input.transferFrom(msg.sender, msg.self, args.amount), output.transfer(msg.sender, available - result.available)"

example : Sends.Claim Convert.invariant Convert.methods "trade" expected := by
  verify_fixed_sends with [Convert.invariant, expected] finish omega

def reversed := fixed_sends Convert.State using Convert.methods "trade" from
  "output.transfer(msg.sender, args.amount), input.transferFrom(msg.sender, msg.self, args.amount)"
def wrongRecipient := fixed_sends Convert.State using Convert.methods "trade" from
  "input.transferFrom(msg.sender, msg.self, args.amount), output.transfer(msg.self, args.amount)"
def wrongAmount := fixed_sends Convert.State using Convert.methods "trade" from
  "input.transferFrom(msg.sender, msg.self, args.amount), output.transfer(msg.sender, args.amount + 1)"
def skipped := fixed_sends Convert.State using Convert.methods "trade" from
  "output.transfer(msg.sender, args.amount)"

#guard_msgs (drop info) in
#check_failure (show Sends.Claim Convert.invariant Convert.methods "trade" reversed from by
  verify_fixed_sends with [Convert.invariant, reversed] finish omega)
#guard_msgs (drop info) in
#check_failure (show Sends.Claim Convert.invariant Convert.methods "trade" wrongRecipient from by
  verify_fixed_sends with [Convert.invariant, wrongRecipient] finish omega)
#guard_msgs (drop info) in
#check_failure (show Sends.Claim Convert.invariant Convert.methods "trade" wrongAmount from by
  verify_fixed_sends with [Convert.invariant, wrongAmount] finish omega)
#guard_msgs (drop info) in
#check_failure (show Sends.Claim Convert.invariant Convert.methods "trade" skipped from by
  verify_fixed_sends with [Convert.invariant, skipped] finish omega)
#guard_msgs (drop info) in
#check_failure (fixed_sends Convert.State using Convert.methods "trade" from "input.transfer(msg.sender, args.bad)")
#guard_msgs (drop info) in
#check_failure (fixed_sends Convert.State using Convert.methods "trade" from "input.transfer(msg.sender)")
#guard_msgs (drop info) in
#check_failure (fixed_sends Convert.State using Convert.methods "trade" from "input.transfer(msg.sender, 0),")

end TestFixedSends
