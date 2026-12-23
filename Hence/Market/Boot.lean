import Lean.Elab.Term
import Hence.Exchange.State
import Hence.Market.Code
import Hence.Proof.Inventory.Boot

namespace Hence.Market
open Exchange (Represents)
open EVM
set_option maxRecDepth 64000
set_option maxHeartbeats 14000000

private def emptyPlan : DSL.Inventory.Scheme := ⟨"Exchange",[],[],[]⟩
private def noSlot (_ : String) := 0

theorem image : Proof.Inventory.Boot.checked emptyPlan noSlot init code = true := by decide +kernel

def initSize : Nat := by_elab return Lean.toExpr init.length
def runtimeSize : Nat := by_elab return Lean.toExpr code.length

theorem size : init.length = initSize ∧ code.length = runtimeSize := by decide +kernel

/-- Linking changes the copy size, zero-byte count and deposit. Compute the
    literals once and check each against the actual constructor and runtime. -/
def intrinsicGas : Nat := by_elab return Lean.toExpr (Deployment.base init)
def constructorGas : Nat := by_elab
  return Lean.toExpr (19 + Proof.Inventory.Boot.returnFee code.length)
def depositGas : Nat := by_elab return Lean.toExpr (Deployment.deposit code)
def creationGas : Nat := intrinsicGas + constructorGas + depositGas

theorem creation (sender addr value gas : Nat) (access : Deployment.AccessList) :
    Deployment.run init sender addr value gas access =
      if value = 0 then
        Deployment.install gas (intrinsicGas + Deployment.accessFee access)
          (creationGas + Deployment.accessFee access) code (Deployment.initial addr access)
      else Deployment.reject gas (intrinsicGas + Deployment.accessFee access)
        (intrinsicGas + Deployment.accessFee access + 22) [] := by
  have base : Deployment.base init = intrinsicGas := by decide +kernel
  have cost : Proof.Inventory.Boot.cost emptyPlan noSlot code addr access = constructorGas := by
    change 19 + 0 + Proof.Inventory.Boot.returnFee code.length = _
    decide +kernel
  have deposit : Deployment.deposit code = depositGas := by decide +kernel
  rw [Proof.Inventory.Boot.runFresh image _ _ _ _ _ ⟨by simp [emptyPlan],by simp [emptyPlan]⟩]
  unfold Proof.Inventory.Boot.receipt
  simp only [base,cost,deposit]
  rw [show intrinsicGas + Deployment.accessFee access + constructorGas + depositGas =
    creationGas + Deployment.accessFee access by unfold creationGas; omega]
  rfl

theorem deploy (sender addr : Nat) (access : Deployment.AccessList) (gas : Nat)
    (enough : creationGas + Deployment.accessFee access ≤ gas) (live : LP.Scope) :
    Deployment.run init sender addr 0 gas access =
      .created code (Deployment.initial addr access) (creationGas + Deployment.accessFee access) ∧
      Represents live (Deployment.initial addr access) DSL.empty ∧ DSL.Exchange.Valid DSL.empty := by
  refine ⟨?_,(Represents.empty live).same rfl,DSL.Exchange.Valid.empty⟩
  rw [creation,ite_eq_left rfl]
  unfold Deployment.install creationGas at *
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

end Hence.Market
