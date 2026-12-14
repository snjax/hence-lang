import FormalEVM.DSL.Account.Migration
import FormalEVM.Proof.Account.Replay

namespace FormalEVM.Proof.Account
open World World.Execution EVM.Deployment
set_option maxRecDepth 6000

/-- Change the code binding at a frame boundary, leaving the entire
    journal intact. This is a state migration function. Authorization and
    an on-chain mechanism for activating new code are separate obligations. -/
def rebind (j : State) (target : Address) (image : Bytes) : State :=
  {j with ledger := {j.ledger with code := fun a =>
    if a = target then image else j.ledger.code a}}

/-- The prefix at the cutover is reachable by the new implementation.
    Subsequent requests start with the old physical storage, including any
    live warmth, transient data and refunds. The old implementation can
    also reproduce the accepted suffix. Frame budgets are independent. -/
structure Migration (c d : DSL.Contract) (priorBound nextBound : Nat)
    (target : Address) (rt image : Bytes) (slot u : String) (e : DSL.Expr)
    (j final : State) (last : DSL.State) (ys : List (Nat × Nat)) : Prop where
  intact : (rebind final target image).ledger.state = final.ledger.state
  linked : Linked target image slot (rebind final target image) last
  reached : DSL.Account.Committed d u DSL.empty ys last
  replay : Reproducible nextBound target image slot u (rebind j target image) ys final last
  resume : ∀ calls, (∀ i ∈ calls, Direct target i.frame) →
    ∃ receipts after post,
      Audit d nextBound target image slot u e calls (rebind final target image) last receipts after post ∧
      DSL.Account.Committed d u DSL.empty (ys ++ updates u calls receipts) post ∧
      DSL.Account.Committed c u DSL.empty (ys ++ updates u calls receipts) post ∧
      Reproducible priorBound target rt slot u final (updates u calls receipts) after post

variable {c d : DSL.Contract} {init init' rt rt' : Bytes} {prices prices' : Prices}
    {intrinsic paid fee intrinsic' paid' fee' gas gas' : Nat} {slot v u : String}
    {e : DSL.Expr} {g h : Bool} {target : Address} {l : Calls.Ledger Accounts}
    {access : AccessList} {j final : State} {last : DSL.State}
    {calls : List Invocation} {receipts : List Outcome}

theorem Linked.rebound (link : Linked target rt slot final last) (image : Bytes) :
    Linked target image slot (rebind final target image) last :=
  ⟨link.native,by simp [rebind],link.rep⟩

theorem Audit.migrate (prior : Audit c (22113+prices.updateCost+fee) target rt slot u e
    calls j DSL.empty receipts final last)
    (old : Package prices c init rt intrinsic paid fee)
    (fresh : Package prices' d init' rt' intrinsic' paid' fee')
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape d slot v u e h) :
    Migration c d (22113+prices.updateCost+fee) (22113+prices'.updateCost+fee')
      target rt rt' slot u e j final last (updates u calls receipts) := by
  have reached := prior.committed.transport source dest
  have start := (Timeline.initialLink prior.history).rebound rt'
  have link := prior.linked.rebound rt'
  obtain ⟨diff,model⟩ := fresh.proofs dest
  refine ⟨rfl,link,reached,start.reproduce fresh dest reached prior.linked prior.outside,?_⟩
  intro future direct
  obtain ⟨rs,after,post,done⟩ := link.audit fresh.closedABI model dest diff direct
  have past := done.committed.transport dest source
  exact ⟨rs,after,post,done,reached.append done.committed,prior.committed.append past,
    prior.linked.reproduce old source past done.linked done.outside⟩

/-- Deploy the old runtime, execute arbitrary direct calls including
    failures, change only the code binding and certify every continuation. -/
theorem Package.upgrade (old : Package prices c init rt intrinsic paid fee)
    (fresh : Package prices' d init' rt' intrinsic' paid' fee')
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape d slot v u e h)
    (native : Calls.precompile target = false) (free : vacant l target)
    (budget : max intrinsic paid + accessFee access ≤ gas) (creator : Address) :
    ∃ j, launch init l creator target gas access = some j ∧
      ∀ calls, (∀ i ∈ calls, Direct target i.frame) →
        ∃ receipts final last, Audit c (22113+prices.updateCost+fee) target rt slot u e
          calls j DSL.empty receipts final last ∧
          Migration c d (22113+prices.updateCost+fee) (22113+prices'.updateCost+fee')
            target rt rt' slot u e j final last (updates u calls receipts) := by
  obtain ⟨_,_,start,installed,_,timeline⟩ := old.history source native free budget creator
  refine ⟨start,installed,?_⟩
  intro requests direct
  obtain ⟨rs,pending,post,done⟩ := timeline requests direct
  exact ⟨rs,pending,post,done,done.migrate old fresh source dest⟩

/-- Alternative fresh deployments accept exactly the same committed
    streams with independent constructor and invocation budgets. -/
theorem Package.sameHistories {frameGas frameGas' : Nat}
    (old : Package prices c init rt intrinsic paid fee)
    (fresh : Package prices' d init' rt' intrinsic' paid' fee')
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape d slot v u e h)
    (native : Calls.precompile target = false) (free : vacant l target)
    (budget : max intrinsic paid + accessFee access ≤ gas)
    (budget' : max intrinsic' paid' + accessFee access ≤ gas')
    (funds : 22113+prices.updateCost+fee ≤ frameGas)
    (funds' : 22113+prices'.updateCost+fee' ≤ frameGas')
    (creator : Address) (ys : List (Nat × Nat)) :
    Reachable init l creator target gas access u frameGas ys ↔
    Reachable init' l creator target gas' access u frameGas' ys := by
  rw [old.reachable source native free budget funds creator ys,
    fresh.reachable dest native free budget' funds' creator ys]
  constructor
  · rintro ⟨t,done⟩
    exact ⟨t,done.transport source dest⟩
  · rintro ⟨t,done⟩
    exact ⟨t,done.transport dest source⟩

end FormalEVM.Proof.Account
