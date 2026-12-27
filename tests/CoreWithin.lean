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
hence_import NestedOffer as Offer from "core/small/NestedOffer.hence"
hence_import BookedFee as Booked from "core/small/BookedFee.hence"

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

hence_import OwnDoor from "core/theorems/words/OwnDoor.hence"

theorem own_door : doors OwnDoor.spec = ["save"] := by native_decide
/-- The twin of a contract that calls itself: it never does, so whoever acts alone still gains nothing. -/
theorem door_shut : ∀ h : Life OwnDoor.spec, ∀ G : Group, h.others G = [] → h.gain G h.now.coin ≤ 0 := by
  intro h G alone
  have := h.gain_within G h.now.coin (J := fun (a : OwnDoor.State) g => g ≤ 0)
    (fun (a : OwnDoor.State) g => g ≤ 0) (fun c => c.sender ∈ h.outside G)
    (Life.only_members alone (by native_decide)) ?_ ?_ ?_
  · exact this
  · rintro c b - - - made
    simp [Spec.paidIn_nonneg]
  · rw [own_door]
    generalize h.outside G = O at *
    intro a c m xs b g va vb real self who kind s j
    each_step s
    all_goals first
      | (simp at kind; done)
      | (simp [Through,paidIn,Request.gain,ether] at *; first | omega | (simp_all; done) | (simp_all; omega) | (repeat' split) <;> omega)
  · generalize h.outside G = O at *
    intro a c m xs b g va vb real self who kind s j
    each_step s
    all_goals
      simp [Through,paidIn,Request.gain,ether] at *
      first | omega | (simp_all; done) | (simp_all; omega) | ((repeat' split) <;> omega)

/-- The same by itself. The token of the gain is a field that nobody writes, so it is as it was at the start. -/
theorem door_shut_alone (h : Life OwnDoor.spec) (G : Group) (all : h.others G = []) : h.gain G h.now.coin ≤ 0 := by auto_hence
/-- What a premise says about such fields holds all the time. -/
theorem two_fields (h : Life Flash.spec) (differ : h.now.asset ≠ h.now.lender) : h.start.asset ≠ h.now.lender := by auto_hence

/-! A contract that writes its books first is ahead by an amount which only the waiting call knows. Then the proof is that no call lets
the books and the gain together grow, by `Life.by_drift`. -/
hence_import OwnBooks from "core/theorems/words/OwnBooks.hence"
theorem share_value (h : Life OwnBooks.spec) (G : Group) (all : h.others G = []) :
    (h.now.totalShares : Int) ≤ - h.gain G h.now.asset := by auto_hence
/-- A definition of the project is opened, also one that uses another one. -/
def owned (s : OwnBooks.State) : Int := s.totalShares
def twice (s : OwnBooks.State) : Int := owned s + owned s
theorem by_name (h : Life OwnBooks.spec) (G : Group) (all : h.others G = []) : twice h.now ≤ - 2 * h.gain G h.now.asset := by auto_hence
/-- A recursive definition stays closed, since the proof need not know what is inside. So does a choice of cases, also inside of another
definition, which is opened. -/
def low : Nat → Nat | 0 => 0 | n+1 => low n
def half (n : Nat) : Nat := if n < 2 then 0 else half (n-2) + 1
def cases (n : Nat) : Nat := match n with | 0 => 1 | n+1 => n
def mixed (s : OwnBooks.State) : Nat := low s.asset + half s.asset + cases s.asset
theorem stays_low (h : Life OwnBooks.spec) : low h.now.totalShares = low h.now.totalAssets → low h.now.totalShares = low h.now.totalAssets := by auto_hence
theorem stays_half (h : Life OwnBooks.spec) (_same : half h.now.totalShares = half h.now.totalAssets) : half h.now.totalAssets = half h.now.totalShares := by auto_hence
theorem stays_cases (h : Life OwnBooks.spec) : cases h.start.asset = cases h.now.asset := by auto_hence
theorem stays_mixed (h : Life OwnBooks.spec) : mixed h.start = mixed h.now := by auto_hence
/-! The same where the contract has no open calls. -/
hence_import Count from "../examples/auto/Count.hence"
def even (s : Count.State) : Nat := low s.total + half s.total
theorem alone_same (h : Life Count.spec) (none : h.calls = []) : even h.now = even h.start := by auto_hence
theorem alone_low (h : Life Count.spec) : low h.now.total = 5 → low h.now.total + half h.now.total = 5 + half h.now.total := by auto_hence
/-- A premise that the proof has no use for does not stop it. -/
theorem only_deposits (h : Life OwnBooks.spec) (G : Group) (all : h.others G = []) (_deposits : ∀ c ∈ h.entries, c.method = "deposit(uint256)") :
    (h.now.totalAssets : Int) + h.gain G h.now.asset ≤ 0 := by auto_hence

open Lean in
#eval show CoreM Unit from do
  for a in (← collectAxioms ``no_free_loan) ++ (← collectAxioms ``door_shut) ++ (← collectAxioms ``door_shut_alone) ++
      (← collectAxioms ``share_value) do
    unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do throwError "{a}"

/-! An address in a statement is any number, and a sum counts real addresses only. That no other number has an entry is a part of the induction
also if others can come in. -/
hence_import OpenShares from "core/small/OpenShares.hence"
theorem covered (h : Life OpenShares.spec) (who : Address) : h.now.sharesOf who ≤ h.now.total := by auto_hence

/- Test accounting with and without a restriction on the history. -/
hence_import EtherJar from "core/theorems/EtherJar.hence"

example (trace : Life EtherJar.spec) (owners : Group) (single : trace.uninterrupted)
    (onlyOwners : trace.others owners = []) : trace.gain owners ether + trace.now.deposits ≤ 0 := by
  auto_hence

example (trace : Life EtherJar.spec) (owners : Group) (onlyOwners : trace.others owners = []) :
    trace.gain owners ether + trace.now.deposits ≤ 0 := by
  auto_hence

/- A successful call advances the epoch by two. A nested call can observe the same starting epoch. -/
hence_import PoolEpoch from "core/theorems/PoolEpoch.hence"

example (run : Life PoolEpoch.spec) (_ : run.uninterrupted) :
    run.now.epoch = run.entries.length * 2 := by
  auto_hence

example (run : Life PoolEpoch.spec) (_ : ∀ call ∈ run.calls, call.inside = []) :
    run.now.epoch = run.entries.length * 2 := by
  auto_hence

/--
error: by_calls: with `during` a statement can speak about the state now, at the start, and one gain. This one says more:
life.now.epoch = life.entries.length * 2
-/
#guard_msgs (error) in
example (run : Life PoolEpoch.spec) : run.now.epoch = run.entries.length * 2 := by
  auto_hence
