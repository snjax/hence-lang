import Hence.Theory

/-! Ready properties in one line. What does not hold names the method, and what the contract does not say is proposed as an
invariant. -/
open Hence.Core

hence_import Pool from "core/theorems/ProductPool.hence"
hence_import WithFee from "core/theorems/ProductPoolWithFee.hence"
hence_import RoundedUp from "core/theorems/ProductPoolRoundedUp.hence"
hence_import Bare from "core/theorems/ProductPoolBare.hence"

/-- Whoever trades alone cannot win one token without losing the other. -/
theorem no_arbitrage : NoArbitrage Pool first second := by auto_hence
theorem no_arbitrage_with_fee : NoArbitrage WithFee first second := by auto_hence
theorem by_hand : NoArbitrage Pool second first := by constant_product y x

/--
error: not proved. Tried: a pool with the reserves x and y, whose product never falls
back: could not show that x * y never falls
-/
#guard_msgs in
example : NoArbitrage RoundedUp first second := by auto_hence

/--
error: not proved. Tried: a pool with the reserves x and y, whose product never falls
if it is always true, add to the contract:
  invariant x == 0 || y > 0
  invariant y == 0 || x > 0
  invariant first != second
-/
#guard_msgs in
example : NoArbitrage Bare first second := by auto_hence

/-- The contract itself is no member of a group, even if the statement names it. -/
example (h : Spec.Life Pool.spec) (token : Nat) : h.gain [h.me] token = h.gain [] token := by simp [Spec.Life.gain, Spec.Life.outside]

/-! ### Vaults with virtual shares -/
hence_import Vault from "core/theorems/TokenVault.hence"
hence_import VaultUp from "core/theorems/TokenVaultRoundedUp.hence"
hence_import Units from "core/theorems/EtherVault.hence"

/-- If all others only deposit, fewer than a million times, nobody takes out more than they have paid. -/
theorem no_inflation : NoInflation Vault asset deposit (10^6) := by auto_hence
theorem no_inflation_of_ether : NoInflation Units ether deposit (10^6) := by auto_hence

/--
error: not proved. Tried: a vault with the assets assets, the shares supply and 1000000 virtual shares
redeem: fits no deposit, redemption or gift that rounds against the caller
-/
#guard_msgs in
example : NoInflation VaultUp asset deposit (10^6) := by auto_hence

/-- error: not proved. Tried: a vault with virtual shares, but deposit adds no number of at least 10000000 to the shares -/
#guard_msgs in
example : NoInflation Vault asset deposit (10^7) := by auto_hence

/-! A life does not tell what others pay in the middle of a call, so tokens are not counted for a contract that lets them in. -/
hence_import Lender from "../examples/core/Lender.hence"
/--
error: failed to synthesize instance of type class
  Lender.spec.OneCallAtATime
-/
#guard_msgs (substring := true) in
example (h : Spec.Life Lender.spec) (G : Spec.Group) : h.gain G Spec.ether ≤ 0 := by intros

open Lean in
#eval show CoreM Unit from do
  for t in [``no_arbitrage,``no_arbitrage_with_fee,``by_hand,``no_inflation,``no_inflation_of_ether] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"
