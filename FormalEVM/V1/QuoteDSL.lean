import FormalEVM.V1.Quote
import FormalEVM.DSL.Examples.V1Complete

namespace FormalEVM.V1.Quote
open DSL.Examples.V1

def allowed (pool caller x y mode amount limit : Nat) : Prop :=
  if mode = 0 then
    caller ≠ pool ∧ 0 < x ∧ 0 < limit ∧ limit ≤ exactIn x y amount
  else
    caller ≠ pool ∧ 0 < x ∧ 0 < amount ∧ amount < y ∧ exactOut x y amount ≤ limit

def debit (x y mode amount : Nat) :=
  if mode = 0 then amount else exactOut x y amount

def credit (x y mode amount : Nat) :=
  if mode = 0 then exactIn x y amount else amount

def acceptFrame (x y asset mode amount : Nat) :=
  ready (debit x y mode amount) (credit x y mode amount) x y asset mode

variable {pool caller x y asset mode amount limit : Nat}

theorem allowed_frame (ok : allowed pool caller x y mode amount limit) :
    (plan pool caller x y asset mode amount limit).2 = acceptFrame x y asset mode amount := by
  by_cases m : mode = 0
  · simp only [allowed,ite_eq_left m] at ok
    obtain ⟨sender,px,minimum,enough⟩ := ok
    simp [plan,acceptFrame,inputPlan,m,Ne.symm sender,Nat.ne_of_gt px,Nat.ne_of_gt minimum,
      Nat.not_lt_of_ge enough,credit,debit]
  · simp only [allowed,ite_eq_right m] at ok
    obtain ⟨sender,px,positive,hy,enough⟩ := ok
    simp [plan,acceptFrame,outputPlan,m,Ne.symm sender,Nat.ne_of_gt px,Nat.ne_of_gt positive,
      hy,Nat.not_lt_of_ge enough,credit,debit]

theorem denied_frame (bad : ¬ allowed pool caller x y mode amount limit) :
    ∃ stack, stack.length ≤ 6 ∧
      (plan pool caller x y asset mode amount limit).2 = stopped stack := by
  unfold plan
  split
  next valid =>
    split
    next m =>
      simp only [allowed,ite_eq_left m] at bad
      simp only [inputPlan]
      split
      · exact ⟨_,by simp,rfl⟩
      split
      · exact ⟨_,by simp,rfl⟩
      · omega
    next m =>
      simp only [allowed,ite_eq_right m] at bad
      simp only [outputPlan]
      split
      · split
        · exact ⟨_,by simp,rfl⟩
        · omega
      · exact ⟨_,by simp,rfl⟩
  · exact ⟨_,by simp,rfl⟩

theorem accepted_iff :
    (plan pool caller x y asset mode amount limit).2 = acceptFrame x y asset mode amount ↔
      allowed pool caller x y mode amount limit := by
  refine ⟨fun h => ?_,allowed_frame⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,declined⟩ := denied_frame (asset := asset) bad
  exact absurd (congrArg EVM.Frame.pc (h.symm.trans declined)) (by decide : ¬600 = 58)

variable {s : DSL.State}

private theorem quote_fits (bound : y ≤ 10^24) (hx : 0 < x) (dx : Nat) :
    exactIn x y dx < 2^256 := by
  by_cases empty : y = 0
  · simp [empty,exactIn]
  have h := input_bound hx (Nat.pos_of_ne_zero empty) dx
  omega

/-- A price is accepted exactly when the corresponding DSL method
    admits its successful trace under both successful token replies. -/
theorem swap_iff (d : Direction) (pre : DSL.Examples.V1.invariant s)
    (user : caller < 2^160) (wire : amount < 2^256) (tolerance : limit < 2^256)
    (bound : s d.output ≤ 10^24) :
    let x := s d.input
    let y := s d.output
    let dy := exactIn x y amount
    (plan 256 caller x y d.inAsset 0 amount limit).2 = ready amount dy x y d.inAsset 0 ↔
    DSL.Examples.V1.admits d.swap (request s caller amount limit) replies
      (settledPlan d caller amount dy dy).toOutcome (d.update s amount dy) := by
  dsimp only
  rw [show ready amount (exactIn (s d.input) (s d.output) amount) (s d.input) (s d.output)
    d.inAsset 0 = acceptFrame (s d.input) (s d.output) d.inAsset 0 amount by rfl,accepted_iff]
  unfold request
  change _ ↔ DSL.Examples.V1.admits d.swap _ _
    {result := .success _,trace := _} _
  refine Iff.trans ?_ (swap_success_iff d).symm
  simp only [allowed,ite_true,pre,user,wire,tolerance,settledPlan,true_and,and_true]
  constructor
  · rintro ⟨sender,hx,pos,enough⟩
    exact ⟨hx,pos,enough,sender,quote_fits bound hx amount⟩
  · rintro ⟨hx,pos,enough,sender,_⟩
    exact ⟨sender,hx,pos,enough⟩

theorem buy_iff (d : Direction) (pre : DSL.Examples.V1.invariant s)
    (user : caller < 2^160) (wire : amount < 2^256) (tolerance : limit < 2^256) :
    let x := s d.input
    let y := s d.output
    let dx := exactOut x y amount
    (plan 256 caller x y d.inAsset 1 amount limit).2 = ready dx amount x y d.inAsset 1 ↔
    DSL.Examples.V1.admits d.buy (request s caller amount limit) replies
      (settledPlan d caller dx amount dx).toOutcome (d.update s dx amount) := by
  dsimp only
  rw [show ready (exactOut (s d.input) (s d.output) amount) amount (s d.input) (s d.output)
    d.inAsset 1 = acceptFrame (s d.input) (s d.output) d.inAsset 1 amount by rfl,accepted_iff]
  unfold request
  change _ ↔ DSL.Examples.V1.admits d.buy _ _
    {result := .success _,trace := _} _
  refine Iff.trans ?_ (buy_success_iff d).symm
  simp only [allowed,ite_eq_right (by decide : ¬1 = 0),pre,user,wire,tolerance,settledPlan,true_and,and_true]
  constructor
  · rintro ⟨sender,hx,pos,hy,enough⟩
    exact ⟨hx,pos,hy,enough,sender⟩
  · rintro ⟨hx,pos,hy,enough,sender⟩
    exact ⟨sender,hx,pos,hy,enough⟩

end FormalEVM.V1.Quote
