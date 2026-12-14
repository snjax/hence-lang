import QuotaProof
import QuotaProperties

namespace Quota.Layout

-- Compose the two independent proofs at the end.
theorem observedReads (admin : Account) :
    Blueprint.Satisfies (impl admin) StableReads :=
  Blueprint.transfer (allHistories admin) (stableReads admin)

-- Every reachable V1 store has the required reserved zeroes.
-- The desired postcondition is stated independently of the write sequence.
theorem migrateFromHistory (admin : Account) {es w}
    (path : Blueprint.Path (impl admin) init es w) (tag : (w version).val = 1) :
    ∃ m b w',
      Rep w (.v1 m) ∧ Valid (.v1 m) ∧
      run admin w ⟨admin, .upgrade⟩ = (w', .ok) ∧
      Rep w' (.v2 b) ∧ Valid (.v2 b) ∧ Carry m b ∧
      (∀ k, k ≠ version → w' k = w k) ∧
      (∀ i, run admin w' ⟨i, .upgrade⟩ = (w', .denied)) := by
  have ready : Valid (.v1 zero) := fun _ => Nat.zero_le _
  obtain ⟨s,_,r,good⟩ := (simulates admin).path path (.v1 zero) ⟨initial,ready⟩
  cases s with
  | v2 b =>
    have two : (w version).val = 2 := r.1
    omega
  | v1 m =>
    obtain ⟨rep,frame⟩ := switchVersion r
    obtain ⟨keep,valid,_⟩ := migration m good
    refine ⟨m,extend m,write w version 2,r,good,?_,rep,valid,keep,frame,?_⟩
    · simp [run,tag]
    · intro i
      have two : (write w version 2 version).val = 2 := rep.1
      simp [run,two]

end Quota.Layout

#print axioms Blueprint.Simulation.refines
#print axioms Blueprint.transfer
#print axioms Blueprint.transfer₂
#print axioms Quota.migration
#print axioms Quota.reset_not_enough
#print axioms Quota.stableReads
#print axioms Quota.Layout.upgradeAuthorized
#print axioms Quota.Layout.everyRequestList
#print axioms Quota.Layout.allHistories
#print axioms Quota.Layout.observedReads
#print axioms Quota.Layout.migrateFromHistory
