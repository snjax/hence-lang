import Hence.Theory

/-! What a contract owes is covered. Here the balance and the sum of what the users were credited are fields, so this is about the arithmetic
alone: the reward for each unit grows by a quotient with an unknown divisor, and every payment is rounded down. -/
open Hence.Core Spec
hence_import Token from "../examples/fixed/Token.hence"
hence_import Rewards from "core/theorems/ordinary/Rewards.hence"
hence_import RewardsMoved from "core/theorems/ordinary/RewardsMoved.hence"
hence_import RewardsRounded from "core/theorems/ordinary/RewardsRounded.hence"
hence_import RewardsOpen from "core/theorems/ordinary/RewardsOpen.hence"
hence_import OneCoin from "core/theorems/ordinary/OneCoin.hence"
hence_import OneCoinRounded from "core/theorems/ordinary/OneCoinRounded.hence"
hence_import ShareBank from "core/theorems/ordinary/ShareBank.hence"
hence_import ShareBankPromise from "core/theorems/ordinary/ShareBankPromise.hence"
hence_import Stakers from "core/theorems/Stakers.hence"
hence_import StakersRounded from "core/theorems/StakersRounded.hence"

theorem covered (h : Life Stakers.spec) : h.now.acc * h.now.total ≤ h.now.debts + h.now.held * 10^18 := by auto_hence

/-- error: not proved by induction over the calls
stake: could not show that this call keeps the statement -/
#guard_msgs in
example (h : Life StakersRounded.spec) : h.now.acc * h.now.total ≤ (h.now.debts + h.now.held) * 10^18 := by by_calls

/-! ### In a history with the token: everybody can be paid at once

No field of the pool adds up its debts. The proof keeps them exact and speaks of every finite group of users. -/
hence_together Pool with pool : Rewards, coin : Token
def Rewards.State.owed (s : Rewards.State) (who : Address) : Nat := (s.User_staked who * s.acc - s.User_debt who) / 10^18
theorem all_paid (h : Pool) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence

/-! A call can change what two users are owed. -/
hence_together Moved with pool : RewardsMoved, coin : Token
def RewardsMoved.State.owed (s : RewardsMoved.State) (who : Address) : Nat := (s.User_staked who * s.acc - s.User_debt who) / 10^18
theorem all_paid_moved (h : Moved) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence

hence_together Rounded with pool : RewardsRounded, coin : Token
def RewardsRounded.State.owed (s : RewardsRounded.State) (who : Address) : Nat := s.User_staked who * s.acc / 10^18 - s.User_debt who
/-- error: not proved. Tried: for every finite group of users, what the contract owes them is at most its balance
not shown
fund: could not show that it brings in what it adds to the debts -/
#guard_msgs in
example (h : Rounded) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence

/-! A pool without a lock: in a common history nobody comes in while it waits, and the report makes this a condition. It owes both tokens. -/
hence_together Open with pool : RewardsOpen, coin : Token
def RewardsOpen.State.owed (s : RewardsOpen.State) (who : Address) : Nat := (s.User_staked who * s.acc - s.User_debt who) / 10^18
theorem all_paid_open (h : Open) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence
theorem all_back_open (h : Open) (own : h.pool.start.stake_coin = h.coin.me) : h.solvent .pool .coin (·.User_staked) := by auto_hence

/-! One token for the stakes and the rewards: the pool owes both from the same balance, so the rewards may not take any of the stakes. -/
hence_together OnePot with pool : OneCoin, coin : Token
def OneCoin.State.owed (s : OneCoin.State) (who : Address) : Nat := s.User_staked who + (s.User_staked who * s.acc - s.User_debt who) / 10^18
theorem all_paid_one (h : OnePot) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence

hence_together OneRounded with pool : OneCoinRounded, coin : Token
def OneCoinRounded.State.owed (s : OneCoinRounded.State) (who : Address) : Nat := s.User_staked who + (s.User_staked who * s.acc / 10^18 - s.User_debt who)
/-- error: not proved. Tried: for every finite group of users, what the contract owes them is at most its balance
not shown
fund: could not show that it brings in what it adds to the debts -/
#guard_msgs in
example (h : OneRounded) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence

/-! A part of a whole: the parts are rounded down, so together they are at most the whole. -/
hence_together Bank with bank : ShareBank, coin : Token
def ShareBank.State.owed (s : ShareBank.State) (who : Address) : Nat := s.Holder_shares who * s.assets / s.supply
theorem all_redeemed (h : Bank) (own : h.bank.start.coin = h.coin.me) : h.solvent .bank .coin (·.owed) := by auto_hence

hence_together Promise with bank : ShareBankPromise, coin : Token
def ShareBankPromise.State.owed (s : ShareBankPromise.State) (who : Address) : Nat := s.Holder_shares who * s.assets / s.supply
/-- error: not proved. Tried: for every finite group of users, what the contract owes them is at most its balance
not shown
earn: could not show that it brings in what it adds to the debt -/
#guard_msgs in
example (h : Promise) (own : h.bank.start.coin = h.coin.me) : h.solvent .bank .coin (·.owed) := by auto_hence

/-- error: not proved. Which token does the contract mean? Give a premise such as `(own : h.pool.start.coin = h.coin.me)` -/
#guard_msgs in
example (h : Pool) : h.solvent .pool .coin (·.owed) := by auto_hence

open Lean in
#eval show CoreM Unit from do
  for t in [``all_paid,``all_paid_moved,``all_paid_open,``all_back_open,``all_paid_one,``all_redeemed] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || ["native_decide","_z3","_cvc5"].any fun x => (a.toString.splitOn x).length > 1 do throwError "{t} rests on {a}"
