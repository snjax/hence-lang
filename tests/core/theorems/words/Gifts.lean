import Hence.Theory
open Hence.Core Hence.Core.Spec

/-! What a group gains from a contract, and what it has afterwards. docs/checking/theorems.md shows these sentences. -/
hence_import OwnBooks from "../OwnBooks.hence"

/-- Whoever has taken out all their shares has lost at most one coin for each call. -/
theorem saver (h : Life OwnBooks.spec) (who : Address) (out : h.now.sharesOf who = 0) :
    - h.gain [who] h.now.asset ≤ h.calls.length := by sorry

hence_import Coins from "../Coins.hence"
hence_import Till from "../Till.hence"
hence_together Shop with coins : Coins, till : Till

/-- What Alice and her friends get from the till, if nobody else does anything. -/
theorem by_gain (h : Shop) (G : Group) (alone : h.others G = []) (paid_in : h.till.now.coin = h.coins.me) :
    h.gain G h.coins.me ≤ 0 := by sorry

/-- What they have afterwards, less what they had at the start. -/
theorem by_change (h : Shop) (G : Group) (alone : h.others G = []) (paid_in : h.till.now.coin = h.coins.me) :
    h.balanceChange G .coins ≤ 0 := by sorry
