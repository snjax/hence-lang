import FormalEVM.Proof.Inventory.Boot
import FormalEVM.Proof.Inventory.Complement.Core

namespace FormalEVM.Proof.Inventory.Complement
open EVM DSL.Inventory

/-- Used only to select constructor writes. The original contract and its
    logical initial state, including the omitted field, stay in the theorem. -/
def physical (d : Scheme) (kept : String) : Scheme :=
  {d with initial := [(kept,get (init d) kept)]}

def checked (d : Scheme) (kept : String) :=
  Boot.checked (physical d kept) (fun _ => 0)

def post (d : Scheme) (kept : String) :=
  Boot.post (physical d kept) (fun _ => 0)

def cost (d : Scheme) (kept : String) :=
  Boot.cost (physical d kept) (fun _ => 0)

def receipt (d : Scheme) (kept : String) :=
  Boot.receipt (physical d kept) (fun _ => 0)

variable {d : Scheme} {kept : String} {initcode rt : Bytes}

theorem run (h : checked d kept initcode rt = true) (sender addr value gas : Nat)
    (access : Deployment.AccessList) :
    Deployment.run initcode sender addr value gas access =
      receipt d kept initcode rt addr value gas access := by
  refine Boot.runFresh (d := physical d kept) (slot := fun _ => 0) h sender addr value gas access ?_
  exact ⟨by simp [physical],fun _ _ => rfl⟩

theorem models (ok : d.Valid) (p : Pair d kept) (addr : Nat) (access : Deployment.AccessList) :
    Models d kept (post d kept addr access) (init d) := by
  let s := Deployment.initial addr access
  have valid : s.Valid := by intro _ _; exact Nat.two_pow_pos _
  have fits : get (init d) kept < modulus := (initial_good d).fits ok p.2
  simp only [post,Boot.post,physical,Boot.applyAll]
  split
  · next z => exact ⟨valid,initial_good d,z.symm⟩
  · exact ⟨valid.store {} 0 fits,initial_good d,Storage.State.store_at _ _ _ _⟩

theorem installed (ok : d.Valid) (p : Pair d kept) (h : checked d kept initcode rt = true)
    {sender addr value gas paid : Nat} {access : Deployment.AccessList}
    {code : Bytes} {s : Storage.State} (caller : sender < 2^160)
    (created : Deployment.run initcode sender addr value gas access = .created code s paid) :
    value = 0 ∧ code = rt ∧ s = post d kept addr access ∧
    paid = Deployment.base initcode + Deployment.accessFee access + cost d kept rt addr access +
      Deployment.deposit rt ∧ paid ≤ gas ∧
    d.contract.initializes sender [] {result := .success 0} (init d) ∧
    (rep d kept).models s (init d) := by
  rw [run h] at created
  dsimp only [receipt,Boot.receipt,Deployment.install,Deployment.reject] at created
  split at created
  · next z =>
    split at created
    · contradiction
    split at created
    · contradiction
    next enough =>
      cases created
      exact ⟨z,rfl,rfl,rfl,Nat.le_of_not_lt enough,
        (initializes ok caller).mpr ⟨rfl,rfl⟩,models ok p addr access⟩
  · split at created <;> first | contradiction | split at created <;> contradiction

end FormalEVM.Proof.Inventory.Complement
