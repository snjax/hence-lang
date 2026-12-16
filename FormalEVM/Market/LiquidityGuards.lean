import FormalEVM.Market.LiquidityPost
import FormalEVM.IR.Auto.ServiceGuardSubset

/-! Project the required preconditions of each liquidity branch from the
    guard schedule certified for the selected entry, including a deadline
    fused into the ABI header. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR.Auto
open ServiceLiquidityEntry (Method Branch)
open ServiceReplay (passes)
open DSL.Exchange (factory token)
open DSL.LP (supply)

def LPGuards (minimum : Nat) (j : State) (f : Frame) (s : DSL.State) (branch : Branch) : Prop :=
  let a := Exchange.ambient j f
  let u := fun k => Token.arg (Pure.input f) (4+32*k)
  match branch with
  | .seed => supply s = 0 ∧ a.timestamp < u 2 ∧ 0 < u 1 ∧ 0 < a.value ∧
      factory s ≠ 0 ∧ token s ≠ 0 ∧ minimum ≤ a.value
  | .add => 0 < supply s ∧ a.timestamp < u 2 ∧ 0 < u 1 ∧ 0 < a.value ∧ 0 < u 0
  | .remove => a.value = 0 ∧ 0 < u 0 ∧ a.timestamp < u 3 ∧ 0 < u 1 ∧ 0 < u 2 ∧ 0 < supply s

theorem AdmittedLP.guards {actions w j f branch live s}
    (h : AdmittedLP actions w j f branch) (rep : Exchange.Represents live (project j f.owner) s) :
    LPGuards w.floor.minimum j f s branch := by
  obtain ⟨shape,p,_,_,g,mem,matched,before,header,tests⟩ := h
  obtain ⟨common,funded,minimum,redeemed,nonpayable,_⟩ := of_decide_eq_true shape
  have yes := of_decide_eq_true (Bool.and_eq_true_iff.mp header).1
  have issue (time : g.before = some w.lpLayout.deadline)
      (passed : passes (snapshot (start j f)) w.lpLayout.common) :
      passes (snapshot (start j f)) [.after 2,.positive 1,.value] := by
    apply passes.subset (tested := Method.issue.guards w.lpLayout) _ common
    have deadline := (Bool.and_eq_true_iff.mp header).2
    rw [time] at deadline
    exact ⟨of_decide_eq_true deadline,passed⟩
  cases branch with
  | seed =>
    obtain ⟨empty,passed,floor,asset,registered⟩ := tests
    have k := issue before passed
    exact ⟨rep.lp.total.symm.trans empty,k.1,k.2.1,k.2.2.1,
      rep.factory ▸ registered,rep.token ▸ asset,minimum.symm ▸ floor⟩
  | add =>
    obtain ⟨full,passed,test⟩ := tests
    have k := issue before passed
    exact ⟨Nat.pos_of_ne_zero (rep.lp.total ▸ full),k.1,k.2.1,k.2.2.1,(passes.subset test funded).1⟩
  | remove =>
    have name := (of_decide_eq_true (Bool.and_eq_true_iff.mp matched).1).1
    have closed := nonpayable g mem name
    have zero := yes.2.resolve_left (by simp [closed])
    have k := passes.subset tests.2 redeemed
    exact ⟨zero,k.1,k.2.1,k.2.2.1,k.2.2.2.1,Nat.pos_of_ne_zero (rep.lp.total ▸ tests.1)⟩

end FormalEVM.Market.Replay
