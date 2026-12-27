import Hence.Theory

/-! Ready properties in one line. What does not hold names the method, and what the contract does not say is proposed as an
invariant. -/
open Hence.Core

hence_import ProductPool as Pool from "core/theorems/ProductPool.hence"
hence_import ProductPoolWithFee as WithFee from "core/theorems/ProductPoolWithFee.hence"
hence_import ProductPoolRoundedUp as RoundedUp from "core/theorems/ProductPoolRoundedUp.hence"
hence_import ProductPoolBare as Bare from "core/theorems/ProductPoolBare.hence"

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
hence_import TokenVault as Vault from "core/theorems/TokenVault.hence"
hence_import TokenVaultRoundedUp as VaultUp from "core/theorems/TokenVaultRoundedUp.hence"
hence_import EtherVault as Units from "core/theorems/EtherVault.hence"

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

/-! A contract that lets others in while it waits. What they do there counts like any other call. -/
hence_import Lender from "../examples/core/Lender.hence"
section
open Spec
/-- Alice, 1, borrows 1000 for the client 2, and Bob, 3, repays it with the toll of 1 while her call is waiting. -/
def repaid : Call where
  ctx := {sender := 1, self := 9}
  input := .method "borrow(address,uint256)" [2,1000]
  acts := [⟨.call 2 1000 {name := "onLoan", inputs := [], outputs := [], view := false} [1000] .abi,.returned [],none,.empty⟩]
  result := {state := .empty, values := [], logs := []}
  inside := [{ctx := {sender := 3, self := 9, value := 1001}, input := .method "repay()" [], result := {state := .empty, values := [], logs := []}}]
example : (repaid.gain [1] ether,repaid.gain [2] ether,repaid.gain [3] ether,repaid.gain [1,2,3] ether) = (0,1000,-1001,-1) := by decide
example : (repaid.all.map (·.caller)) = [3,1] := by decide
/-- If the group is alone, nobody else came in meanwhile either. -/
example (h : Life Lender.spec) (G : Group) (alone : h.others G = []) (c : Call) (m : c ∈ h.calls) (e : Entered) (i : e ∈ c.inside) :
    e.caller ∈ h.outside G := by
  refine Life.only_members alone (by native_decide) e ?_
  simp only [Life.entries,List.drop_zero,List.mem_flatMap,Call.all]
  exact ⟨c,m,List.mem_append_left _ i⟩
end
/-- error: Lender lets others in while it waits (`during`). The ready theorems do not cover such a contract yet -/
#guard_msgs in
example : NoInflation Lender ether deposit (10^6) := by auto_hence

open Lean in
#eval show CoreM Unit from do
  for t in [``no_arbitrage,``no_arbitrage_with_fee,``by_hand,``no_inflation,``no_inflation_of_ether] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"
