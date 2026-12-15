import FormalEVM.IR.Auto.Remote.Local.Sound

namespace FormalEVM.IR.Auto.FrameProof.Remote.Local

/-- Pin the peers selected by the constructor, including any alias of the
new contract. A creation-time failure or external request is rejected. -/
def configured {σ : Type} (rt : EVM.Bytes) (addr : World.Address)
    (peers : Images) (targets : σ → List Nat) (result : DSL.Fixed.Flow σ)
    (codes : List EVM.Bytes) : Bool :=
  match result with
  | .done a => registered (fun b => if b = addr then rt else peers b) codes (targets a)
  | _ => false

variable {σ : Type} {rt : EVM.Bytes} {addr : World.Address}
    {peers : Images} {targets : σ → List Nat} {result : DSL.Fixed.Flow σ}
    {codes : List EVM.Bytes}

/-- Reuse a checked catalog across deployments with different addresses. -/
theorem fromCatalog (catalog : Catalog codes)
    (ok : configured rt addr peers targets result codes = true) :
    ∀ a, result = .done a →
      RegistryOn (fun b => if b = addr then rt else peers b) (targets a) := by
  intro a h
  rw [h] at ok
  exact Catalog.checked catalog ok

/-- Check both the deployment-specific pinning and all supported images. -/
theorem fromBytes {limit : Nat}
    (ok : (configured rt addr peers targets result codes &&
      codes.all (fun code => check code limit)) = true) :
    ∀ a, result = .done a →
      RegistryOn (fun b => if b = addr then rt else peers b) (targets a) := by
  obtain ⟨installed,available⟩ := (Bool.and_eq_true _ _).mp ok
  exact fromCatalog
    (fun code h => totalImage (List.all_eq_true.mp available code h)) installed

end FormalEVM.IR.Auto.FrameProof.Remote.Local
