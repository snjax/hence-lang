import Hence.Theory

/-! Contracts that owe their users what a table says, with its sum in a field. A deposit writes the sum as `total = ?`, so what a call
does to it follows only from the entries that it changes. Two tokens may also be the same one. Then both sums are owed in it. -/
open Hence.Core Hence.Core.Spec
hence_import Swap from "core/callees/Swap.hence"
hence_import Pledge from "core/round/Pledge/Pledge.hence"
hence_import Pool from "core/unseen/StakingPool.hence"

theorem swap_two (h : Life Swap.spec) (G : Group) : h.others G = [] → h.now.token 0 ≠ h.now.token 1 →
    h.gain G (h.now.token 0) + h.now.reserve 0 ≤ 0 ∧ h.gain G (h.now.token 1) + h.now.reserve 1 ≤ 0 := by auto_hence
theorem swap_same (h : Life Swap.spec) (G : Group) : h.others G = [] → h.now.token 0 = h.now.token 1 →
    h.gain G (h.now.token 0) + h.now.reserve 0 + h.now.reserve 1 ≤ 0 := by auto_hence

theorem pledge_two (h : Life Pledge.spec) (G : Group) : h.others G = [] → h.now.gold ≠ h.now.coin →
    h.gain G h.now.coin + h.now.cash ≤ 0 ∧ h.gain G h.now.gold + h.now.locked ≤ 0 := by auto_hence
theorem pledge_same (h : Life Pledge.spec) (G : Group) : h.others G = [] → h.now.gold = h.now.coin →
    h.gain G h.now.coin + h.now.cash + h.now.locked ≤ 0 := by auto_hence

theorem stake_two (h : Life Pool.spec) (G : Group) : h.others G = [] → h.now.asset ≠ h.now.prize →
    h.gain G h.now.asset + h.now.staked ≤ 0 := by auto_hence
-- With one token `claim` pays from the rewards, and the statement does not say that these cover what is owed.
/--
error: not proved by induction over the calls
claim: could not show that this call keeps the statement
-/
#guard_msgs in
theorem stake_same (h : Life Pool.spec) (G : Group) : h.others G = [] → h.now.asset = h.now.prize →
    h.gain G h.now.asset + h.now.staked ≤ 0 := by auto_hence
