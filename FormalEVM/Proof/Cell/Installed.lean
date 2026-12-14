import FormalEVM.Proof.Cell.Certified

namespace FormalEVM.Proof
open EVM

variable {c : DSL.Contract} {init rt code : Bytes} {intrinsic paid fee : Nat}
  {creator account value budget used : Nat} {access : EVM.Deployment.AccessList} {s : Storage.State}

/-- Exact creation criterion, including access-list charges, for every
    certified zero-initialized contract. Both budgets are explicit. -/
theorem Deployment.Price.created (cert : Deployment.Price c init rt intrinsic paid) :
    EVM.Deployment.run init creator account value budget access = .created code s used ↔
      value = 0 ∧ max intrinsic paid + EVM.Deployment.accessFee access ≤ budget ∧
      code = rt ∧ s = EVM.Deployment.initial account access ∧
      used = paid + EVM.Deployment.accessFee access := by
  rw [cert.receipt]
  unfold EVM.Deployment.install EVM.Deployment.reject
  split <;> split <;> try split
  all_goals simp_all [eq_comm] <;> omega

theorem Cell.Package.installed {prices : Cell.Prices}
    (cert : Cell.Package prices c init rt intrinsic paid fee)
    (sender : creator < 2^160)
    (created : EVM.Deployment.run init creator account value budget access = .created code s used) :
    value = 0 ∧ code = rt ∧ s = EVM.Deployment.initial account access ∧
      used = paid + EVM.Deployment.accessFee access ∧
      c.initializes creator [] {result := .success 0} DSL.empty ∧
      ∀ slot, Cell.Represents slot s DSL.empty := by
  obtain ⟨zero,_,rfl,rfl,rfl⟩ := cert.deployment.created.mp created
  exact ⟨zero,rfl,rfl,rfl,
    (cert.deployment.initSpec creator (decide_eq_true sender) _ _).mpr ⟨rfl,rfl⟩,
    fun _ => ⟨rfl,by change 0 < modulus; decide⟩⟩

end FormalEVM.Proof
