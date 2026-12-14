import FormalEVM.LP.Code
import FormalEVM.LP.Layout
import FormalEVM.Proof.Inventory.Boot

namespace FormalEVM.LP
open EVM
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

/-- Standalone component. The exchange, not these nine methods, can mint
    and burn shares. Fresh deployment installs a zero supply. -/
private def emptyPlan : DSL.Inventory.Scheme := ⟨"LiquidityToken",[],[],[]⟩
private def noSlot (_ : String) := 0

theorem image : Proof.Inventory.Boot.checked emptyPlan noSlot init code = true := by decide +kernel

theorem size : init.length = 542 ∧ code.length = 523 := by decide +kernel

theorem creation (sender addr value gas : Nat) (access : Deployment.AccessList) :
    Deployment.run init sender addr value gas access =
      if value = 0 then
        Deployment.install gas (61610 + Deployment.accessFee access)
          (166347 + Deployment.accessFee access) code (Deployment.initial addr access)
      else Deployment.reject gas (61610 + Deployment.accessFee access)
        (61610 + Deployment.accessFee access + 22) [] := by
  have base : Deployment.base init = 61610 := by decide +kernel
  have cost : Proof.Inventory.Boot.cost emptyPlan noSlot code addr access = 137 := by
    change 19 + 0 + Proof.Inventory.Boot.returnFee code.length = _
    decide +kernel
  have deposit : Deployment.deposit code = 104600 := by decide +kernel
  rw [Proof.Inventory.Boot.runFresh image _ _ _ _ _ ⟨by simp [emptyPlan],by simp [emptyPlan]⟩]
  unfold Proof.Inventory.Boot.receipt
  simp only [base,cost,deposit]
  rw [show 61610 + Deployment.accessFee access + 137 + 104600 =
    166347 + Deployment.accessFee access by omega]
  rfl

theorem deploy (sender addr : Nat) (access : Deployment.AccessList) (gas : Nat)
    (enough : 166347 + Deployment.accessFee access ≤ gas) (live : Scope) :
    Deployment.run init sender addr 0 gas access =
      .created code (Deployment.initial addr access) (166347 + Deployment.accessFee access) ∧
      Represents live (Deployment.initial addr access) DSL.empty ∧ DSL.LP.Valid DSL.empty := by
  refine ⟨?_,(Represents.empty live).same rfl,DSL.LP.Valid.empty⟩
  rw [creation,ite_eq_left rfl]
  unfold Deployment.install
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

end FormalEVM.LP
