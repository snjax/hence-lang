import Hence.Theory

/-! Contracts that owe their users what a table says, with its sum in a field. A deposit writes the sum as `total = ?`, so what a call
does to it follows only from the entries that it changes. Two tokens may also be the same one. Then both sums are owed in it. -/
open Hence.Core Hence.Core.Spec
hence_import Swap from "core/callees/Swap.hence"
hence_import Pledge from "core/round/Pledge/Pledge.hence"
hence_import StakingPool as Pool from "core/unseen/StakingPool.hence"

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

/-- An amount that a comparison chooses gets one name in all places. -/
example (x y z w : Nat) (h : z = (if y < x then x - y else 0) * w / 7) (k : (if y < x then x - y else 0) * w / 7 ≤ (if y < x then x - y else 0)) :
    z ≤ if y < x then x - y else 0 := by
  name_choices
  rename_i g _
  guard_target =ₛ z ≤ g
  omega

/-- An invariant says once that two tokens differ, and `simp` may meet them in the other order. -/
example (s : Nat → Nat) (v : s 0 < 5 ∧ ¬ s 1 = s 2) : (if s 2 = s 1 then 1 else 0) = 0 := by
  note_different
  guard_hyp different : ¬ s 2 = s 1
  simp [different]

/-! Ether that goes into a new contract is a gain for a group with this contract. The caller of `leave` owns the purse and can empty it. -/
hence_import Nest from "core/theorems/ordinary/Nest.hence"
/--
error: not proved by induction over the calls
leave: could not show that this call keeps the statement
-/
#guard_msgs in
theorem nest_pays (h : Life Nest.spec) (G : Group) : h.gain G ether ≤ 0 := by auto_hence
example (G : Group) (a n : Nat) (m : a ∈ G) : Request.gain G ether (.create "Purse" [] [] n,.returned [a]) = n := by simp [Request.gain,m]
example (G : Group) (a n : Nat) (m : a ∉ G) : Request.gain G ether (.create "Purse" [] [] n,.returned [a]) = 0 := by simp [Request.gain,m]
example (G : Group) (n : Nat) (said : List UInt8) : Request.gain G ether (.create "Purse" [] [] n,.failed said) = 0 := rfl

/-! The gain begins with what the creator pays in. Keep gives the ether of its creation to nobody, so the creator has lost it. -/
hence_import Keep from "core/theorems/words/Keep.hence"
/--
error: not proved by induction over the calls
the creation: could not show the statement
-/
#guard_msgs in
theorem keep_loses (h : Life Keep.spec) (G : Group) : 0 ≤ h.gain G ether := by auto_hence
theorem keep_wins (h : Life Keep.spec) (G : Group) : h.gain G ether ≤ 0 := by auto_hence
