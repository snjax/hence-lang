import ir.Bindings
import token.VM

namespace IR.V1
open AMM AMM.V1
open Dispatch (M flag)
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000

def initProgram : Fixed.Program := ⟨creation,(Fixed.scan creation).2.2,rfl⟩
def zero : Store := fun _ => 0
def deploy (h : Fixed.Hash) (self caller value : Nat) :=
  Fixed.exec initProgram ⟨h,self,caller,Dispatch.calldata [] value,false⟩ 32 creation [] {} zero []

theorem installed : (creation.drop 12).take 4568 = runtime := by decide +kernel

theorem constructor (h : Fixed.Hash) (self caller value : Nat) :
    deploy h self caller value = .ok runtime [] zero := by
  rw [← installed]
  rfl

theorem setup (e : Frame) (m : Store) (h : accepts ABI.V1.setup e.d)
    (nv : e.d.value = 0) (live : e.static = false) (nz : e.d.load 4 ≠ 0)
    (clean : e.d.load 4 >>> 160 = 0) :
    let s := setupState e zero
    invoke e zero m = .ok s [] [] ∧ s 3 = 0 ∧ s 6 = e.d.load 4 ∧ s 7 = e.caller ∧
    (∀ i, i > 7 → s i = 0) := by
  rw [callBound,pc0_setup e zero m h]
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · simp [reject,branch,flag,write,nv,clean,nz,live,zero]
  · intro i hi
    simp [setupState,put,zero,show i ≠ 7 by omega,show i ≠ 6 by omega,show i ≠ 2 by omega,
      show i ≠ 1 by omega,show i ≠ 0 by omega]

theorem initialized (e : Frame) (s m : Store) (h : accepts ABI.V1.setup e.d)
    (taken : s 6 ≠ 0 ∨ s 7 ≠ 0) : invoke e s m = .revert := by
  rw [callBound,pc0_setup e s m h]
  have no : s 6 ||| s 7 ≠ 0 := by simp; tauto
  simp [reject,branch,no]
end IR.V1
