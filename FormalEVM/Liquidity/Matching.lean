import FormalEVM.Liquidity.Job

namespace FormalEVM.Liquidity.Job
open World World.Execution DSL.Examples.Liquidity
open DSL.Examples.V1 (Direction replies exactIn exactOut settledPlan)
open FormalEVM.V1 (amount limit amount_lt limit_lt dx dy exchange)
set_option maxRecDepth 6000
set_option maxHeartbeats 350000

variable {t : Job} {f : Frame} {s : DSL.State}

private theorem swapSuccess (d : Direction) (buy : Bool) (s : DSL.State) (lp n m : Nat)
    (wire : n < 2^256) (fit : m < 2^256)
    (ok : V1.Quote.allowed 256 lp (s d.input) (s d.output) buy.toNat n m)
    (small : V1.Quote.credit (s d.input) (s d.output) buy.toNat n < 2^256)
    (cap : V1.Quote.credit (s d.input) (s d.output) buy.toNat n ≤ s d.output) :
    let a := V1.Quote.debit (s d.input) (s d.output) buy.toNat n
    let b := V1.Quote.credit (s d.input) (s d.output) buy.toNat n
    Success s lp (if buy then d.buy else d.swap) [n,m] false replies
      (settledPlan d lp a b (V1.result buy a b)) (d.update s a b) := by
  cases buy
  · change lp ≠ 256 ∧ 0 < s d.input ∧ 0 < m ∧ m ≤ exactIn (s d.input) (s d.output) n at ok
    have positive : 0 < s d.output := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ok.2.2.1 ok.2.2.2)
      (show exactIn (s d.input) (s d.output) n ≤ s d.output from cap)
    exact Success.swap (s := s) (lp := lp) d wire fit ok.2.1 positive ok.2.2.1 ok.2.2.2 ok.1 small
  · change lp ≠ 256 ∧ 0 < s d.input ∧ 0 < n ∧ n < s d.output ∧
      exactOut (s d.input) (s d.output) n ≤ m at ok
    exact Success.buy (s := s) (lp := lp) d wire fit ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 ok.1

theorem trade_matches (d : Direction) (buy : Bool) (bound : Bounds s) (owner : f.owner.val = 256)
    (ok : Quote.Allowed f buy (s d.input) (s d.output)) : (trade d buy).Matches f s := by
  have sized := V1.sizes f d buy s (bound.reserves d).2 ok
  have args : arguments (Pure.input f) (Quote.trade d buy) = [amount f,limit f] := by
    cases d <;> cases buy <;> rfl
  rw [Matches,api,Quote.trade_name,args]
  rw [Quote.Allowed,owner] at ok
  exact swapSuccess d buy s f.sender.val (amount f) (limit f) (amount_lt f) (limit_lt f)
    ok sized.2.1 sized.2.2

theorem Matches.specification (m : t.Matches f s) (pre : Valid s) (rw : f.readOnly = false) :
    ∀ out next, Admits t.api f s replies out next ↔
      out = (t.plan f s).toOutcome ∧ next = t.post f s := by
  intro out next
  have wire : DSL.Ty.address.fits f.sender.val = true := by simp [DSL.Ty.fits,f.sender.isLt]
  rw [Admits,message,rw,DSL.Contract.admits_iff_attempt DSL.Examples.Liquidity.checked wire pre.invariant]
  unfold Matches at m
  have unique := (m.solved pre).2
  simp only [m.attempt pre f.sender.isLt,Option.some.injEq,exists_eq_left',unique]

end FormalEVM.Liquidity.Job
