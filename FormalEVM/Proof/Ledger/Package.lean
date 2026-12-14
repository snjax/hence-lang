import FormalEVM.Proof.Ledger.Creation
import FormalEVM.Proof.Ledger.Runtime

namespace FormalEVM.Proof.Ledger
open EVM DSL.Ledger

/-- The public obligation depends on the submitted source, runtime and
    creation literals. There is no lookup table or code generator in its type. -/
structure Package (raw : List Nat) (d : Scheme) (initcode rt : Bytes) : Prop where
  translation : Translation raw d
  creation : ∀ sender, sender < 2^160 → ∀ addr value gas access,
    Deployment.run initcode sender addr value gas access =
      receipt d initcode rt sender addr value gas access
  genesis : ∀ sender, sender < 2^160 → ∀ addr access,
    (∀ out t, d.contract.initializes sender [] out t ↔
      out = {result := .success 0} ∧ t = initial d sender) ∧
    DSL.LP.Valid (initial d sender) ∧ d.Fixed (initial d sender) ∧
    ∀ live, LP.Represents live (post d sender addr access) (initial d sender)
  runtime : Runtime d rt
  unique : ∀ i m n, IR.Ledger.Accepts d i m → IR.Ledger.Accepts d i n → m = n

theorem certify {raw : List Nat} {d : Scheme} {initcode rt : Bytes}
    (r : IR.Ledger.Table) (client : Bytes)
    (src : (DSL.Source.parse raw).toOption = some d.program)
    (ok : d.check = true)
    (body : r.check d client = true)
    (bytes : rt = IR.Ledger.image client)
    (init : boot d initcode rt = true) : Package raw d initcode rt :=
  ⟨⟨⟨src⟩,ok⟩,fun _ who => deploy init who,
    fun _ who _ _ => ⟨fun _ _ => initializes ok who,initial_valid ok _,initial_fixed _ _,
      fun _ => represented d who _ _ _⟩,bytes.symm ▸ runtime ok body,
    fun _ _ _ => IR.Ledger.Table.unique body⟩

theorem Package.installed {raw : List Nat} {d : Scheme} {initcode rt : Bytes}
    (cert : Package raw d initcode rt) {sender addr gas : Nat} {access : Deployment.AccessList}
    (who : sender < 2^160)
    (enough : Deployment.base initcode + Deployment.accessFee access +
      cost d rt sender addr access + Deployment.deposit rt ≤ gas) :
    ∃ used, Deployment.run initcode sender addr 0 gas access =
      .created rt (post d sender addr access) used ∧ used ≤ gas ∧
    d.contract.initializes sender [] {result := .success 0} (initial d sender) ∧
    DSL.LP.Valid (initial d sender) ∧ d.Fixed (initial d sender) ∧
    ∀ live, LP.Represents live (post d sender addr access) (initial d sender) := by
  rw [cert.creation sender who]
  obtain ⟨init,valid,fixed,rep⟩ := cert.genesis sender who addr access
  dsimp only [receipt,Deployment.install]
  rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact ⟨_,rfl,enough,(init _ _).mpr ⟨rfl,rfl⟩,valid,fixed,rep⟩

end FormalEVM.Proof.Ledger
