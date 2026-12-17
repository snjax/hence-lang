import FormalEVM.IR.Auto.ServiceAdmits

/-! Transfer a proof for arbitrary invocation series to request journals.
    A discarded attempt executes in its own opening. The next request sees
    that opening, but no effects from the discarded invocation. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution Proof
attribute [local irreducible] run

def TotalSeries (allowed : Frame → Prop) (j : State) : Prop :=
  ∀ calls : List Invocation, (∀ i ∈ calls, allowed i.frame) →
    ∃ receipts last, series calls j = some (receipts,last)

namespace TotalSeries
variable {allowed : Frame → Prop} {j : State} {i : Invocation} {o : Outcome}

theorem enter (total : TotalSeries allowed j) (v : Invocation) :
    TotalSeries allowed (v.enter j) := by
  obtain ⟨_,op⟩ := v
  cases op with
  | none => exact total
  | some op =>
    rintro (_|⟨⟨frame,opening⟩,rest⟩) fit
    · exact ⟨[],_,rfl⟩
    obtain ⟨rs,k,ran⟩ := total (⟨frame,some (opening.getD op)⟩ :: rest)
      (by simpa using fit)
    refine ⟨rs,k,?_⟩
    cases opening <;> exact ran

theorem next (total : TotalSeries allowed j) (fit : allowed i.frame)
    (ran : run (i.enter j) i.frame = some o) :
    TotalSeries allowed o.pending := by
  intro calls all
  obtain ⟨rs,k,h⟩ := total (i::calls) (by simpa [fit] using all)
  rw [series,ran] at h
  cases eq : series calls o.pending with
  | none => simp [eq] at h
  | some pair => exact ⟨pair.1,pair.2,rfl⟩

theorem journal (total : TotalSeries allowed j) {xs : List Request}
    (inputs : ∀ i ∈ xs, i.free ∧ allowed i.frame) :
    ∃ qs k, driveJournal j xs = some (qs,k) := by
  induction xs generalizing j with
  | nil => exact ⟨[],j,rfl⟩
  | cons i xs ih =>
    obtain ⟨free,fit⟩ := inputs i (.head _)
    obtain ⟨_,_,one⟩ := total [i.toInvocation] (by simpa)
    rw [series] at one
    obtain ⟨o,ran,_⟩ := Option.bind_eq_some_iff.mp one
    have pre : i.before j = i.enter j := by simp [Request.before,free.2]
    have credit : i.credit j = i.enter j := by simp [Request.credit,pre,Calls.Ledger.transfer,free.1]
    have post : TotalSeries allowed (i.settle j o) := by
      simp only [Request.settle,pre,free.2,Attempt.finish]
      split
      · split
        · exact total.next fit ran
        · exact total.enter i.toInvocation
      · exact total.enter i.toInvocation
    obtain ⟨qs,k,tail⟩ := ih post (fun _ m => inputs _ (.tail _ m))
    refine ⟨i.record j o :: qs,k,?_⟩
    have actual : run (i.credit j) i.frame = some o := credit.symm ▸ ran
    simp only [driveJournal,free.payable j,not_true_eq_false,ite_false,actual,
      bind,Option.bind,pure,Pure.pure,tail]

end TotalSeries
end FormalEVM.IR.Auto.ServiceReplay
