import FormalEVM.IR.Auto.Batch.RoleSeed
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer

namespace TestRoleSeed
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer IR.Auto IR.Auto.Batch

interface Coin {
  external transferFrom(address, address, uint256) : bool
}

-- Different field names, guard order and write order than PoolShares.
contract Vault (s, msg) {
  state first, second : address
  state issued : Nat
  state tickets : Nat[address]

  internal collect(a, b, payer, pool) : Nat => do
    requireTrue s.first Coin.transferFrom(payer, pool, a)
    requireTrue s.second Coin.transferFrom(payer, pool, b)
    return a
  internal launch(a, b) : Nat => do
    require (0 < b ∧ 0 < a)
    require (s.issued = 0)
    collect(a, b, msg.sender, msg.self)

  external openPool(a : uint256, b : uint256) => do
    let n ← launch(a, b)
    update s { issued += n, tickets[msg.sender] += n }
  external bootstrap(a : uint256, b : uint256) => do
    let n ← launch(a, b)
    update s { issued = n, tickets[msg.sender] += n }
  external ignoreSupply(a : uint256, b : uint256) => do
    require (0 < a ∧ 0 < b)
    let n ← collect(a, b, msg.sender, msg.self)
    update s { issued += n, tickets[msg.sender] += n }
  external allowZeroX(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < b)
    let n ← collect(a, b, msg.sender, msg.self)
    update s { issued += n, tickets[msg.sender] += n }
  external allowZeroY(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < a)
    let n ← collect(a, b, msg.sender, msg.self)
    update s { issued += n, tickets[msg.sender] += n }
  external wrongPayer(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < a ∧ 0 < b)
    let n ← collect(a, b, msg.self, msg.self)
    update s { issued += n, tickets[msg.sender] += n }
  external wrongRecipient(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < a ∧ 0 < b)
    let n ← collect(a, b, msg.sender, msg.sender)
    update s { issued += n, tickets[msg.sender] += n }
  external wrongPayment(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < a ∧ 0 < b)
    let n ← collect(a, a, msg.sender, msg.self)
    update s { issued += n, tickets[msg.sender] += n }
  external wrongSupply(a : uint256, b : uint256) => do
    let n ← launch(a, b)
    update s { issued += b, tickets[msg.sender] += n }
  external wrongHolder(a : uint256, b : uint256) => do
    let n ← launch(a, b)
    update s { issued += n, tickets[msg.self] += n }
  external wrongAmount(a : uint256, b : uint256) => do
    let n ← launch(a, b)
    update s { issued += n, tickets[msg.sender] += b }
  external eraseOthers(a : uint256, b : uint256) => do
    let n ← launch(a, b)
    let balance := s.tickets msg.sender
    let total ← checked (balance + n)
    return {«state» := {s with issued := n, tickets := fun k => if k = msg.sender then total else 0}}
  external wrongCoin(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < a ∧ 0 < b)
    requireTrue s.first Coin.transferFrom(msg.sender, msg.self, a)
    requireTrue s.first Coin.transferFrom(msg.sender, msg.self, b)
    update s { issued += a, tickets[msg.sender] += a }
  external extraCall(a : uint256, b : uint256) => do
    let n ← launch(a, b)
    requireTrue s.second Coin.transferFrom(msg.sender, msg.self, b)
    update s { issued += n, tickets[msg.sender] += n }
}

set_option maxHeartbeats 400000
set_option maxRecDepth 12000

-- Even the mutants have well-formed dialogues. Their rejection below must
-- depend on the seed rule, which also checks the values and local updates.
example : ∀ d ∈ Vault.methods, Dialogue.Ordered d := by
  verify_dialogues Vault.methods

example : Timed.SeedRule Vault.methods[0] Vault.State.first Vault.State.second
    Vault.State.tickets Vault.State.issued := by
  verify_seed Vault.methods

example : Timed.SeedRule Vault.methods[1] Vault.State.first Vault.State.second
    Vault.State.tickets Vault.State.issued := by
  verify_seed Vault.methods

local macro "reject_seed " i:num : command =>
  `(example : Timed.SeedRule Vault.methods[$i] Vault.State.first Vault.State.second
      Vault.State.tickets Vault.State.issued ∨ True := by
    fail_if_success (left; verify_seed Vault.methods; done)
    exact Or.inr True.intro)

reject_seed 2
reject_seed 3
reject_seed 4
reject_seed 5
reject_seed 6
reject_seed 7
reject_seed 8
reject_seed 9
reject_seed 10
reject_seed 11
reject_seed 12
reject_seed 13

-- Both methods acknowledge success. Only the second needs two peers.
contract Tickets (s, msg) {
  state first, second : address
  state tickets : Nat[address]

  external transfer(dst : address, n : uint256) : bool =>
    update s { tickets[msg.sender] -= n, tickets[dst] += n }

  external deposit(n : uint256) : bool => do
    requireTrue s.first Coin.transferFrom(msg.sender, msg.self, n)
    requireTrue s.second Coin.transferFrom(msg.sender, msg.self, n)
    update s { tickets[msg.sender] += n }
}

def localOnly := [Tickets.methods[0]]

example : Dependencies (fun _ _ => False) localOnly := by
  verify_requests localOnly with []

example : Dependencies (fun s r => r.target ∈ [s.first, s.second]) Tickets.methods := by
  verify_requests Tickets.methods with [send]

-- Restricting the policy to the first peer must reject the continuation.
example : True := by
  fail_if_success
    have wrong : Dependencies (fun s r => r.target = s.first) Tickets.methods := by
      verify_requests Tickets.methods with [send]
  trivial

end TestRoleSeed
