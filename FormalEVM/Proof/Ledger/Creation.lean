import FormalEVM.Proof.Ledger.Grant
import FormalEVM.DSL.Ledger.Genesis
import FormalEVM.Proof.Inventory.BootEntry
import FormalEVM.Proof.Inventory.BootReturn

namespace FormalEVM.Proof.Ledger
open EVM DSL.Ledger Inventory.Boot

def boot (d : Scheme) (initcode rt : Bytes) :=
  decide (initcode.length ≤ 49152) && Deployment.validCode rt &&
  header initcode && grant initcode 9 d.amount && trailer initcode rt (endPC 9 d.amount)

def post (d : Scheme) (sender addr : Nat) (access : Deployment.AccessList) :=
  seeded (Deployment.initial addr access) sender d.amount

def cost (d : Scheme) (rt : Bytes) (sender addr : Nat) (access : Deployment.AccessList) :=
  19 + grantFee (Deployment.initial addr access) sender d.amount + returnFee rt.length

def receipt (d : Scheme) (initcode rt : Bytes)
    (sender addr value gas : Nat) (access : Deployment.AccessList) :=
  let intrinsic := Deployment.base initcode + Deployment.accessFee access
  if value = 0 then
    Deployment.install gas intrinsic (intrinsic + cost d rt sender addr access + Deployment.deposit rt)
      rt (post d sender addr access)
  else Deployment.reject gas intrinsic (intrinsic + 22) []

variable {d : Scheme} {initcode rt : Bytes} {sender : Nat}

theorem refund (d : Scheme) (sender addr : Nat) (access : Deployment.AccessList) :
    (post d sender addr access).refund = 0 := by
  have ne : LP.units sender ≠ 1 := by unfold LP.units; omega
  by_cases z : d.amount = 0 <;>
    simp [post,seeded,z,Deployment.initial,Storage.State.store,Storage.refundDelta,ne]

theorem represented (d : Scheme) (who : sender < 2^160)
    (live : LP.Scope) (addr : Nat) (access : Deployment.AccessList) :
    LP.Represents live (post d sender addr access) (initial d sender) := by
  constructor
  · have ne : 1 ≠ LP.units sender := by unfold LP.units; omega
    by_cases z : d.amount = 0 <;>
      simp [initial,post,seeded,z,Storage.State.store,Deployment.initial,ne,DSL.LP.supply,
        show ∀ n, DSL.LP.mint DSL.empty sender n (.scalar "shares") = n from
          fun n => by simpa [DSL.LP.supply,DSL.empty] using DSL.LP.supply_mint DSL.empty sender n]
  · intro a _
    rw [initial,DSL.LP.balance_mint]
    have ne : LP.units a ≠ 1 := by unfold LP.units; omega
    have self : LP.units a = LP.units sender ↔ sender = a := by unfold LP.units; omega
    by_cases z : d.amount = 0 <;>
      simp [post,seeded,z,Storage.State.store,Deployment.initial,ne,self,DSL.LP.balance,DSL.empty]
  · intro a b _
    rw [initial,DSL.LP.allowance_mint]
    have large := LP.limit_ge a b
    have ne : LP.limit a b ≠ 1 := by omega
    by_cases z : d.amount = 0 <;>
      simp [post,seeded,z,Storage.State.store,Deployment.initial,ne,
        Ne.symm (LP.distinct who a b),DSL.LP.allowance,DSL.empty]

theorem deploy (checked : boot d initcode rt = true) (who : sender < 2^160)
    (addr value gas : Nat) (access : Deployment.AccessList) :
    Deployment.run initcode sender addr value gas access =
      receipt d initcode rt sender addr value gas access := by
  simp only [boot,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨small,code⟩,head⟩,stores⟩,endCode⟩ := checked
  dsimp only [receipt]
  by_cases z : value = 0
  · subst value
    rw [ite_eq_left rfl]
    refine Deployment.success small code (refund d sender addr access) ?_ gas
    intro budget
    have pre := Storage.join (Storage.Path.ofPure (entry head))
      (applyGrant (addr := addr) (s := Deployment.initial addr access) stores who (fun _ => rfl))
    obtain ⟨last,halt⟩ := copy endCode ⟨[],0⟩
    exact Storage.stop (Storage.join pre (Storage.Path.ofPure last))
      (Storage.step_halt halt) budget
  · rw [ite_eq_right z]
    exact Deployment.reversion small (deny head z _ _) gas

end FormalEVM.Proof.Ledger
