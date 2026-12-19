import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
import Hence.DSL.Fixed.Sends

open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer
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

-- Both traces would match if a truncated difference counted as zero.
def underflow := fixed_sends Convert.State using Convert.methods "trade" from
  "input.transferFrom(msg.sender, msg.self, args.amount), output.transfer(msg.sender, args.amount + (3 - 5))"
def hidden := fixed_sends Convert.State using Convert.methods "trade" from
  "input.transferFrom(msg.sender + 0 * (args.amount - (args.amount + 1)), msg.self, args.amount), output.transfer(msg.sender, args.amount)"

#guard_msgs (drop info) in
#check_failure (show Sends.Claim Convert.invariant Convert.methods "trade" underflow from by
  verify_fixed_sends with [Convert.invariant, underflow] finish omega)
#guard_msgs (drop info) in
#check_failure (show Sends.Claim Convert.invariant Convert.methods "trade" hidden from by
  verify_fixed_sends with [Convert.invariant, hidden] finish omega)
#guard_msgs (drop info) in
#check_failure (fixed_sends Convert.State using Convert.methods "trade" from "input.transfer(msg.sender, 3 / 0)")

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

contract Payout (s, msg) {
  state asset, owner : address
  external pay(amount : uint256) => do
    insist (msg.sender = s.owner) "owner only"
    if amount = 0 then .reason "empty"
    else if amount > 100 then .fail
    else
      requireTrue s.asset Asset.transfer(msg.sender, amount)
      .done ⟨s, [], []⟩
  external fund(amount : uint256) => do
    transferFrom s.asset msg.sender msg.self amount
    if amount = 0 then .reason "empty"
    if amount > 100 then .fail
    transfer s.asset s.owner amount
    unchanged s
  external openPay(amount : uint256) => do
    requireTrue s.asset Asset.transfer(msg.sender, amount)
    unchanged s
  external optionalPay(amount : uint256) => do
    insist (msg.sender = s.owner) "owner only"
    if amount = 0 then unchanged s
    else
      requireTrue s.asset Asset.transfer(msg.sender, amount)
      unchanged s
}

-- The recipient equality is available only after the successful insist.
def paid := fixed_sends Payout.State using Payout.methods "pay" from
  "asset.transfer(owner, args.amount)"

example : Sends.Claim Payout.invariant Payout.methods "pay" paid := by
  verify_fixed_sends with [Payout.invariant, paid] finish omega

def funded := fixed_sends Payout.State using Payout.methods "fund" from
  "asset.transferFrom(msg.sender, msg.self, args.amount), asset.transfer(owner, args.amount)"

example : Sends.Claim Payout.invariant Payout.methods "fund" funded := by
  verify_fixed_sends with [Payout.invariant, funded] finish omega

def redirected := fixed_sends Payout.State using Payout.methods "pay" from
  "asset.transfer(msg.self, args.amount)"
def incomplete := fixed_sends Payout.State using Payout.methods "fund" from
  "asset.transferFrom(msg.sender, msg.self, args.amount)"

#guard_msgs (drop info) in
#check_failure (show Sends.Claim Payout.invariant Payout.methods "openPay" paid from by
  verify_fixed_sends with [Payout.invariant, paid] finish omega)
-- Skipping a send on a successful zero-amount branch is observable.
#guard_msgs (drop info) in
#check_failure (show Sends.Claim Payout.invariant Payout.methods "optionalPay" paid from by
  verify_fixed_sends with [Payout.invariant, paid] finish omega)
#guard_msgs (drop info) in
#check_failure (show Sends.Claim Payout.invariant Payout.methods "pay" redirected from by
  verify_fixed_sends with [Payout.invariant, redirected] finish omega)
#guard_msgs (drop info) in
#check_failure (show Sends.Claim Payout.invariant Payout.methods "fund" incomplete from by
  verify_fixed_sends with [Payout.invariant, incomplete] finish omega)

end TestFixedSends
