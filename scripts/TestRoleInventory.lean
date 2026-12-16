import FormalEVM.IR.Auto.Batch.PairInventory
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
import FormalEVM.DSL.Fixed.Balances

namespace TestInventory
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer IR.Auto IR.Auto.Batch

interface Coin {
  view totalSupply() : uint256
  view balanceOf(address) : uint256
  external transfer(address, uint256) : bool
  external transferFrom(address, address, uint256) : bool
}

-- Reorder the guards and compare the two replies in reverse order.
contract Pool (s, msg) {
  state first, second, tickets : address
  state issued : Nat

  internal collect(a, b, dst, n) => do
    requireTrue s.first Coin.transferFrom(msg.sender, msg.self, a)
    requireTrue s.second Coin.transferFrom(msg.sender, msg.self, b)
    requireTrue s.tickets Coin.transfer(dst, n)
    update s { issued = a }

  internal launch(a, b, dst, n) => do
    require (0 < b ∧ 0 < a)
    require (s.issued = 0)
    let held ← readFrom s.tickets Coin.balanceOf(msg.self)
    let reported ← readFrom s.tickets Coin.totalSupply()
    require (reported = held)
    collect(a, b, dst, n)

  external start(a : uint256, b : uint256) => launch(a, b, msg.sender, a)
  external wrongDestination(a : uint256, b : uint256) => launch(a, b, msg.self, a)
  external wrongAmount(a : uint256, b : uint256) => launch(a, b, msg.sender, b)

  external noComparison(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < a ∧ 0 < b)
    let held ← readFrom s.tickets Coin.balanceOf(msg.self)
    let reported ← readFrom s.tickets Coin.totalSupply()
    require (held ≤ reported)
    collect(a, b, msg.sender, a)

  external wrongQuery(a : uint256, b : uint256) => do
    require (s.issued = 0 ∧ 0 < a ∧ 0 < b)
    let held ← readFrom s.tickets Coin.balanceOf(msg.self)
    let reported ← readFrom s.first Coin.totalSupply()
    require (held = reported)
    collect(a, b, msg.sender, a)
}

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

example : ∀ d ∈ Pool.methods, Dialogue.Ordered d := by verify_dialogues Pool.methods

example : Timed.InventoryRule Pool.methods[0] Pool.State.first Pool.State.second
    Pool.State.tickets Pool.State.issued := by
  verify_inventory Pool.methods

local macro "reject_inventory " i:num : command =>
  `(example : True := by
    fail_if_success
      have wrong : Timed.InventoryRule Pool.methods[$i] Pool.State.first Pool.State.second
          Pool.State.tickets Pool.State.issued := by verify_inventory Pool.methods
    trivial)

reject_inventory 1
reject_inventory 2
reject_inventory 3
reject_inventory 4

-- The provider law checks stability even if the numeric meaning of a supply
-- reply has no independent proof.
set_option linter.unusedVariables false in
contract Credits (s, msg) {
  state entries : Nat[address]
  state limits : Nat[address, address]
  view balanceOf(k : address) : uint256 => s.entries k
  external transfer(dst : address, n : uint256) : bool =>
    update s { entries[msg.sender] -= n, entries[dst] += n }
  external transferFrom(src : address, dst : address, n : uint256) : bool =>
    update s { entries[src] -= n, entries[dst] += n, limits[src, msg.sender] -= n unless max }
  view totalSupply() : uint256 => 7
}

example : Asset.Standard Credits.State.entries Credits.methods := by
  verify_asset Credits.methods at 0, 1, 2

end TestInventory
