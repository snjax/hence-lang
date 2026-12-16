import FormalEVM.IR.Auto.Batch.RoleShares
import FormalEVM.DSL.Fixed.CheckedMax
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer

namespace TestRoleShares
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer IR.Auto IR.Auto.Batch

interface Asset {
  view balanceOf(address) : uint256
  external transfer(address, uint256) : bool
  external transferFrom(address, address, uint256) : bool
}

-- The fields, methods and order of writes differ from PoolShares.
contract Vault (s, msg) {
  state tickets : Nat[address]
  state first, second : address
  state issued : Nat

  internal pay(n, u, v, recipient) : Nat => do
    require (0 < n ∧ n ≤ s.tickets msg.sender)
    let x ← readFrom s.first Asset.balanceOf(msg.self)
    let y ← readFrom s.second Asset.balanceOf(msg.self)
    let a ← checkedMax (a * s.issued ≤ n * x)
    let b ← checkedMax (b * s.issued ≤ n * y)
    require (0 < a ∧ 0 < b ∧ u ≤ a ∧ v ≤ b)
    requireTrue s.first Asset.transfer(msg.sender, a)
    requireTrue s.second Asset.transfer(recipient, b)
    return n

  external joinPool(n : uint256, u : uint256, v : uint256) => do
    require (0 < n)
    let x ← readFrom s.first Asset.balanceOf(msg.self)
    let y ← readFrom s.second Asset.balanceOf(msg.self)
    let a ← checkedMin (n * x ≤ a * s.issued)
    let b ← checkedMin (n * y ≤ b * s.issued)
    require (a ≤ u ∧ b ≤ v)
    requireTrue s.first Asset.transferFrom(msg.sender, msg.self, a)
    requireTrue s.second Asset.transferFrom(msg.sender, msg.self, b)
    update s { issued += n, tickets[msg.sender] += n }

  external leavePool(n : uint256, u : uint256, v : uint256) => do
    let burned ← pay(n, u, v, msg.sender)
    update s { issued -= burned, tickets[msg.sender] -= burned }
  external wrongHolder(n : uint256, u : uint256, v : uint256) => do
    let burned ← pay(n, u, v, msg.sender)
    update s { issued -= burned, tickets[msg.self] -= burned }
  external wrongSupply(n : uint256, u : uint256, v : uint256) => do
    let burned ← pay(n, u, v, msg.sender)
    update s { issued = burned, tickets[msg.sender] -= burned }
  external wrongLimit(n : uint256, u : uint256, _v : uint256) => do
    let burned ← pay(n, u, u, msg.sender)
    update s { issued -= burned, tickets[msg.sender] -= burned }
  external wrongRecipient(n : uint256, u : uint256, v : uint256) => do
    let burned ← pay(n, u, v, msg.self)
    update s { issued -= burned, tickets[msg.sender] -= burned }
  external eraseOthers(n : uint256, u : uint256, v : uint256) => do
    let burned ← pay(n, u, v, msg.sender)
    let next ← checked (s.issued - burned)
    let balance := s.tickets msg.sender
    let left ← checked (balance - burned)
    return {«state» := {s with issued := next, tickets := fun k => if k = msg.sender then left else 0}}
  external roundedDown(n : uint256, u : uint256, v : uint256) => do
    require (0 < n)
    let x ← readFrom s.first Asset.balanceOf(msg.self)
    let y ← readFrom s.second Asset.balanceOf(msg.self)
    let a ← checkedMin (n * x ≤ a * s.issued)
    let b ← checkedMax (b * s.issued ≤ n * y)
    require (a ≤ u ∧ b ≤ v)
    requireTrue s.first Asset.transferFrom(msg.sender, msg.self, a)
    requireTrue s.second Asset.transferFrom(msg.sender, msg.self, b)
    update s { issued += n, tickets[msg.sender] += n }
}

set_option maxHeartbeats 400000
set_option maxRecDepth 12000

example : Timed.SharesRule Vault.methods[0] .add Vault.State.first Vault.State.second
    Vault.State.tickets Vault.State.issued := by
  verify_shares Vault.methods

example : Timed.SharesRule Vault.methods[1] .remove Vault.State.first Vault.State.second
    Vault.State.tickets Vault.State.issued := by
  verify_shares Vault.methods

-- Require a well-typed rule even when verification is expected to fail.
local macro "reject_shares " i:num side:term : command =>
  `(example : Timed.SharesRule Vault.methods[$i] $side Vault.State.first Vault.State.second
      Vault.State.tickets Vault.State.issued ∨ True := by
    fail_if_success (left; verify_shares Vault.methods; done)
    exact Or.inr True.intro)

reject_shares 2 .remove
reject_shares 3 .remove
reject_shares 4 .remove
reject_shares 5 .remove
reject_shares 6 .remove
reject_shares 7 .add

end TestRoleShares
