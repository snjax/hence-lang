import Hence.Theory

/-! `auto_hence` on ordinary statements, which no ready theorem fits. The contracts and most statements are those of somebody who
used the command for the first time. What is false stays open, and the message names the method that breaks it. -/
open Hence.Core Hence.Core.Spec
hence_import Coin from "core/theorems/ordinary/Coin.hence"
hence_import Box from "core/theorems/ordinary/Box.hence"
hence_import LeakyBox from "core/theorems/ordinary/LeakyBox.hence"
hence_import Auction from "core/theorems/ordinary/Auction.hence"
hence_import Gift from "core/theorems/ordinary/Gift.hence"
hence_import Careless from "core/theorems/ordinary/Careless.hence"
hence_import TokenVault as Vault from "core/theorems/TokenVault.hence"
hence_import Exchange from "../examples/core/Exchange.hence"

theorem owner_stays : ∀ h : Life Coin.spec, h.now.boss = h.creator.sender := by auto_hence
/-- Only the owner makes the supply grow. -/
theorem only_the_owner : ∀ h : Life Coin.spec,
    (∀ c ∈ h.calls, c.caller ≠ h.now.boss) → h.now.total ≤ h.start.total := by auto_hence
theorem without_mint : ∀ h : Life Coin.spec, (∀ c ∈ h.calls, c.method ≠ "mint") → h.now.total = h.start.total := by auto_hence
theorem never_negative : ∀ h : Life Coin.spec, h.now.total ≥ 0 := by auto_hence
theorem part_of_all : ∀ h : Life Coin.spec, ∀ a : Address, h.now.Person_money a ≤ h.now.total := by auto_hence

/-- Who only saves still owns everything that he paid in, whatever the others do. -/
theorem nobody_takes_mine : ∀ h : Life Box.spec, ∀ a : Address,
    (∀ c ∈ h.calls, c.caller = a → c.method = "save") → 0 ≤ h.gain [a] h.now.coin + h.now.Saver_saved a := by auto_hence
/-- The box can pay everybody. -/
def Solvent (p) [OneCallAtATime p] [M : Model p] (coin owed jar : M.State → Nat) : Prop :=
  ∀ h : Life p, ∀ G : Group, h.others G = [] → h.gain G (coin h.now) + owed h.now + jar h.now ≤ 0
theorem solvent : Solvent Box.spec Box.State.coin Box.State.owed Box.State.jar := by auto_hence
theorem who_does_nothing : ∀ h : Life Box.spec, ∀ a : Address,
    (∀ c ∈ h.calls, c.caller ≠ a) → h.start.Saver_saved a ≤ h.now.Saver_saved a := by auto_hence

/-- The group is named by a field. It is the same one all the time, because no method changes that field. -/
theorem keeper_pays_nothing : ∀ h : Life Box.spec, (∀ c ∈ h.calls, c.caller = h.now.keeper → c.method = "emptyJar") →
    0 ≤ h.gain [h.now.keeper] h.now.coin := by auto_hence

theorem bids_grow : ∀ h : Life Auction.spec, h.start.best ≤ h.now.best := by auto_hence
theorem shares_of_all : ∀ h : Life Vault.spec, ∀ a : Address, h.now.Holder_shares a ≤ h.now.supply := by auto_hence
/-- Ether that goes along with a call counts as well as ether that is sent. -/
theorem ether_is_there : ∀ h : Life Gift.spec, ∀ G : Group, h.others G = [] → h.gain G ether + h.now.total ≤ 0 := by auto_hence
theorem tokens_stay : ∀ h : Life Exchange.spec, h.now.token = h.start.token := by auto_hence

/--
error: not proved by induction over the calls
mint: could not show that this call keeps the statement
-/
#guard_msgs in
theorem supply_stays : ∀ h : Life Coin.spec, h.now.total ≤ h.start.total := by auto_hence
/--
error: not proved by induction over the calls
leave: could not show that this call keeps the statement
-/
#guard_msgs in
theorem leaky : Solvent LeakyBox.spec LeakyBox.State.coin LeakyBox.State.owed LeakyBox.State.jar := by auto_hence
/--
error: not proved by induction over the calls
grab: could not show that this call keeps the statement
-/
#guard_msgs in
theorem nobody_wins_ether : ∀ h : Life Gift.spec, ∀ G : Group, h.gain G ether ≤ 0 := by auto_hence
/-- A token can answer `false`. Then nobody has paid, although the contract asked for it. Where the source looks at the answer, all is well. -/
def Covered (few : String → Prop) : Prop :=
  ∀ h : Life Careless.spec, ∀ G : Group, h.others G = [] → (∀ c ∈ h.calls, few c.method) → h.gain G h.now.coin + h.now.total ≤ 0
/--
error: not proved by induction over the calls
save: could not show that this call keeps the statement
-/
#guard_msgs in
theorem careless : Covered fun _ => True := by auto_hence
theorem careful : Covered (· ≠ "save") := by auto_hence

-- A single balance can receive both credits and pay the debit. The total comes only from the sum.
hence_import FeeTransfer from "core/theorems/ordinary/FeeTransfer.hence"
hence_import ExtraFee from "core/theorems/ordinary/ExtraFee.hence"
hence_import SameTotal from "core/small/SameTotal.hence"

theorem fixed_supply (h : Life FeeTransfer.spec) : h.now.total = h.start.total := by auto_hence
theorem never_burns (h : Life ExtraFee.spec) : h.start.total ≤ h.now.total := by auto_hence
-- The second debit may cover the fee even if one or both credits return to the payer.
theorem sponsored_supply (h : Life ExtraFee.spec) (paid : ∀ c ∈ h.calls, c.method = "sponsored") :
    h.now.total = h.start.total := by auto_hence
-- Even a single credit and a simple transfer need the address bound on the caller.
theorem deposits_only (h : Life SameTotal.spec) : h.start.total ≤ h.now.total := by auto_hence
/--
error: not proved by induction over the calls
move: could not show that this call keeps the statement
-/
#guard_msgs in
theorem undercharged (h : Life ExtraFee.spec) : h.now.total = h.start.total := by auto_hence
