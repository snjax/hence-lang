import Hence.Theory

/-! Amounts in a contract that lets others in while it waits, by `Life.gain_within`. -/
open Hence.Core Hence.Core.Spec

hence_import Lender from "../examples/core/Lender.hence"

/-- While a loan is out, others can only repay it and ask what it is. -/
theorem open_methods : doors Lender.spec = ["repay","owed"] := by native_decide

/-- A group that acts alone never gets more ether from the lender than it has paid, less what is left there. While the client has the
money, the group can be ahead by the loan. `by_calls` finds that by itself: `lent` is 0 again after every call. -/
theorem no_free_loan : ∀ h : Life Lender.spec, ∀ G : Group, h.others G = [] → h.gain G ether + h.now.assets ≤ 0 := by
  auto_hence

/-! Other contracts with `during`, and other statements. -/
hence_import Flash from "../examples/pools/Flash.hence"
hence_import Float from "core/small/Float.hence"
hence_import Offer from "core/small/NestedOffer.hence"
hence_import Booked from "core/small/BookedFee.hence"

theorem same_asset (h : Life Flash.spec) : h.now.asset = h.start.asset ∧ h.now.lender = h.start.lender := by auto_hence
-- While others are in, neither of the two is 0.
theorem closed (h : Life Offer.spec) : h.now.open = 0 ∧ h.now.price = 0 := by auto_hence
theorem pays_nobody (h : Life Booked.spec) (G : Group) : h.gain G ether ≤ 0 := by auto_hence

/-- error: not proved by induction over the calls and what others do during them
repay: others can call it during another call, and it was not shown that it keeps the statement there
repay: could not show that this call keeps the statement -/
#guard_msgs in
example (h : Life Booked.spec) (G : Group) : h.gain G ether = 0 := by by_calls
/-- error: not proved by induction over the calls and what others do during them
lend: could not show that this call keeps the statement
visit: could not show that this call keeps the statement -/
#guard_msgs in
example (h : Life Float.spec) : h.now.lent = 0 := by by_calls

open Lean in
#eval show CoreM Unit from do
  for a in ← collectAxioms ``no_free_loan do
    unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do throwError "{a}"
