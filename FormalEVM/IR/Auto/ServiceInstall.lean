import FormalEVM.Proof.Inventory.Boot

/-! Reusable deployment goal for services with no constructor inputs and
    zero initial storage. Check the actual creation bytes independently
    against the separately supplied runtime and the exact advertised price. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open EVM Proof.Inventory.Boot

private def blank : DSL.Inventory.Scheme := ⟨"Service", [], [], []⟩
private def noSlot (_ : String) := 0

def installs (initcode rt : Bytes) (base total : Nat) : Bool :=
  checked blank noSlot initcode rt &&
    decide (Deployment.base initcode = base ∧
      base + (19 + returnFee rt.length) + Deployment.deposit rt = total)

def Installation (initcode rt : Bytes) (base total : Nat) : Prop :=
  ∀ (sender addr value gas : Nat) (access : Deployment.AccessList),
    Deployment.run initcode sender addr value gas access =
      if value = 0 then
        Deployment.install gas (base + Deployment.accessFee access)
          (total + Deployment.accessFee access) rt (Deployment.initial addr access)
      else Deployment.reject gas (base + Deployment.accessFee access)
        (base + Deployment.accessFee access + 22) []

theorem installation {initcode rt : Bytes} {base total : Nat}
    (h : installs initcode rt base total = true) :
    Installation initcode rt base total := by
  obtain ⟨check,prices⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨fee,rfl⟩ := of_decide_eq_true prices
  intro sender addr value gas access
  rw [runFresh check sender addr value gas access ⟨by simp [blank],by simp [blank]⟩]
  have localFee : cost blank noSlot rt addr access = 19 + returnFee rt.length := rfl
  have initial : post blank noSlot addr access = Deployment.initial addr access := rfl
  unfold receipt
  simp only [fee,localFee,initial]
  rw [show base + Deployment.accessFee access + (19 + returnFee rt.length) + Deployment.deposit rt =
    base + (19 + returnFee rt.length) + Deployment.deposit rt + Deployment.accessFee access by omega]

end FormalEVM.IR.Auto.ServiceReplay
