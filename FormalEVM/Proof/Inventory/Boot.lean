import FormalEVM.Proof.Inventory.BootEntry
import FormalEVM.Proof.Inventory.BootWrites
import FormalEVM.Proof.Inventory.BootReturn
import FormalEVM.DSL.Inventory.Creation

/- Exact deployment at any budget, value, address and access list. The
   constructor proposal is untrusted. The Lean check uses the input bytes,
   the declarative initializers, layout and the separate runtime literal. -/
namespace FormalEVM.Proof.Inventory.Boot
open EVM DSL.Inventory

def checked (d : Scheme) (slot : String → Nat) (initcode rt : Bytes) :=
  decide (initcode.length ≤ 49152) &&
  Deployment.validCode rt &&
  header initcode &&
  writes slot initcode d.initial 9 &&
  trailer initcode rt (lastPC slot d.initial 9)

def cost (d : Scheme) (slot : String → Nat) (rt : Bytes)
    (addr : Nat) (access : Deployment.AccessList) :=
  19 + charges slot d.initial (Deployment.initial addr access) + returnFee rt.length

def receipt (d : Scheme) (slot : String → Nat) (initcode rt : Bytes)
    (addr value gas : Nat) (access : Deployment.AccessList) : Deployment.Receipt :=
  let intrinsic := Deployment.base initcode + Deployment.accessFee access
  if value = 0 then
    Deployment.install gas intrinsic (intrinsic + cost d slot rt addr access + Deployment.deposit rt)
      rt (post d slot addr access)
  else Deployment.reject gas intrinsic (intrinsic + 22) []

variable {d : Scheme} {slot : String → Nat} {initcode rt : Bytes}

theorem runFresh (h : checked d slot initcode rt = true)
    (sender addr value gas : Nat) (access : Deployment.AccessList)
    (fresh : Fresh slot d.initial (Deployment.initial addr access)) :
    Deployment.run initcode sender addr value gas access =
      receipt d slot initcode rt addr value gas access := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨small,code⟩,head⟩,stores⟩,endCode⟩ := h
  dsimp only [receipt]
  by_cases z : value = 0
  · subst value
    rw [ite_eq_left rfl]
    refine Deployment.success small code (refund fresh) ?_ gas
    intro budget
    have pre := Storage.join (Storage.Path.ofPure (entry head))
      (pathWrites sender addr fresh stores)
    obtain ⟨last,halt⟩ := copy endCode ⟨[],0⟩
    exact Storage.stop (Storage.join pre (Storage.Path.ofPure last))
      (Storage.step_halt halt) budget
  · rw [ite_eq_right z]
    exact Deployment.reversion small (deny head z _ _) gas

theorem run (ok : d.Valid) (l : Layout d slot) (h : checked d slot initcode rt = true)
    (sender addr value gas : Nat) (access : Deployment.AccessList) :
    Deployment.run initcode sender addr value gas access =
      receipt d slot initcode rt addr value gas access :=
  runFresh h sender addr value gas access (Fresh.start ok l addr access)

theorem installed (ok : d.Valid) (l : Layout d slot) (h : checked d slot initcode rt = true)
    {sender addr value gas paid : Nat} {access : Deployment.AccessList}
    {code : Bytes} {s : Storage.State} (caller : sender < 2^160)
    (created : Deployment.run initcode sender addr value gas access = .created code s paid) :
    value = 0 ∧ code = rt ∧ s = post d slot addr access ∧
    paid = Deployment.base initcode + Deployment.accessFee access + cost d slot rt addr access +
      Deployment.deposit rt ∧ paid ≤ gas ∧
    d.contract.initializes sender [] {result := .success 0} (init d) ∧
    Models d slot s (init d) := by
  rw [run ok l h] at created
  dsimp only [receipt,Deployment.install,Deployment.reject] at created
  split at created
  · next z =>
    split at created
    · contradiction
    split at created
    · contradiction
    next enough =>
      cases created
      exact ⟨z,rfl,rfl,rfl,Nat.le_of_not_lt enough,
        (initializes ok caller).mpr ⟨rfl,rfl⟩,models ok l addr access⟩
  · split at created <;> first | contradiction | split at created <;> contradiction

end FormalEVM.Proof.Inventory.Boot
