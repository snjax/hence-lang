import FormalEVM.Exchange.State
import FormalEVM.Proof.Inventory.Boot

namespace FormalEVM.Exchange
open EVM
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

private def emptyPlan : DSL.Inventory.Scheme := ⟨"Exchange",[],[],[]⟩
private def noSlot (_ : String) := 0

theorem image : Proof.Inventory.Boot.checked emptyPlan noSlot init code = true := by decide +kernel

theorem size : init.length = 1058 ∧ code.length = 1039 := by decide +kernel

theorem creation (sender addr value gas : Nat) (access : Deployment.AccessList) :
    Deployment.run init sender addr value gas access =
      if value = 0 then
        Deployment.install gas (69792 + Deployment.accessFee access)
          (277827 + Deployment.accessFee access) code (Deployment.initial addr access)
      else Deployment.reject gas (69792 + Deployment.accessFee access)
        (69792 + Deployment.accessFee access + 22) [] := by
  have base : Deployment.base init = 69792 := by decide +kernel
  have cost : Proof.Inventory.Boot.cost emptyPlan noSlot code addr access = 235 := by
    change 19 + 0 + Proof.Inventory.Boot.returnFee code.length = _
    decide +kernel
  have deposit : Deployment.deposit code = 207800 := by decide +kernel
  rw [Proof.Inventory.Boot.runFresh image _ _ _ _ _ ⟨by simp [emptyPlan],by simp [emptyPlan]⟩]
  unfold Proof.Inventory.Boot.receipt
  simp only [base,cost,deposit]
  rw [show 69792 + Deployment.accessFee access + 235 + 207800 =
    277827 + Deployment.accessFee access by omega]
  rfl

theorem deploy (sender addr : Nat) (access : Deployment.AccessList) (gas : Nat)
    (enough : 277827 + Deployment.accessFee access ≤ gas) (live : LP.Scope) :
    Deployment.run init sender addr 0 gas access =
      .created code (Deployment.initial addr access) (277827 + Deployment.accessFee access) ∧
      Represents live (Deployment.initial addr access) DSL.empty ∧ DSL.Exchange.Valid DSL.empty := by
  refine ⟨?_,(Represents.empty live).same rfl,DSL.Exchange.Valid.empty⟩
  rw [creation,ite_eq_left rfl]
  unfold Deployment.install
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

end FormalEVM.Exchange
