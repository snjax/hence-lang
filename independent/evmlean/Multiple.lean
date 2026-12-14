import Transport
import FormalEVM.Proof.LibraryABI

namespace FormalEVM.Bridge.Pure
open FormalEVM.EVM

variable {c : DSL.Contract} {init rt : Bytes} {base total cost : Nat}
    {invalid unknown : Input → Nat} {rs : List Proof.LibraryABI.Row}

/-- The invoice covers valid rows, bad lengths, value and unknown selectors. -/
structure Multiple (_ : Proof.LibraryABI.Certified c init rt base total invalid unknown rs)
    (cost : Nat) : Prop where
  cert : Proof.LibraryABI.Certified c init rt base total invalid unknown rs
  deploy : Implements init (Proof.boot rt cost)
  call : Implements rt (Proof.LibraryABI.invoice rs invalid unknown)

theorem multiple (cert : Proof.LibraryABI.Certified c init rt base total invalid unknown rs)
    (creation : ∀ i gas, run init i gas = (Proof.boot rt cost i).settle gas)
    (deploy : Equivalent init) (call : Equivalent rt) : Multiple cert cost :=
  ⟨cert, deploy.certifies creation, call.certifies cert.actual⟩

open Proof.LibraryABI

/-- Exhaustive observable outcomes. A bad call matches no ABI row at all.
    An undefined arithmetic result is instead a valid call with its own price. -/
def MultipleClassified (_ : Certified c init rt base total invalid unknown rs) : Prop :=
  ∀ s : Ethereum.State, Entry rt s → ∀ fuel, gas s < fuel →
    let i := input s
    let reject := if allowed i then unknown i else invalid i
    ((∀ sig, ¬ World.Surface.Decodes c sig i) ∧
      Matches s (Bill.settle ⟨reject,true,[]⟩ (gas s)) (reference s fuel)) ∨
    ∃ r ∈ rs, World.Surface.Decodes c r.method.toSignature i ∧ World.Surface.Single c i ∧
      (∀ ctx : DSL.Context, ctx.args = World.Surface.args r.method.toSignature i →
        DSL.Ty.address.fits ctx.sender = true → ∀ out t,
        c.admits r.method.name ctx [] out t ↔
          out = DSL.Outcome.ofValue (Proof.output r.method i) ∧ t = ctx.read) ∧
      Matches s ((charge r i).settle (gas s)) (reference s fuel)

theorem Multiple.classified {cert : Certified c init rt base total invalid unknown rs}
    (h : Multiple cert cost) : MultipleClassified cert := by
  intro s state fuel enough i reject
  have actual := h.call s state fuel enough
  change Matches s ((invoice rs invalid unknown i).settle (gas s)) _ at actual
  unfold invoice at actual
  by_cases ok : allowed i
  · rw [ite_eq_left ok] at actual
    cases eq : find rs (EVM.read 4 i.data) with
    | none =>
      left
      refine ⟨?_,?_⟩
      · rintro _ ⟨member,decodes⟩
        obtain ⟨r,mem,rfl⟩ := (cert.members _).mp member
        have row := cert.checked _ mem
        rw [((row.decodes i).mp decodes).2,row.identified] at eq
        contradiction
      · rw [eq] at actual
        unfold reject
        rw [ite_eq_left ok]
        exact actual
    | some r =>
      obtain ⟨mem,id⟩ := found eq
      have decodes := ((cert.checked _ mem).decodes i).mpr ⟨ok,id⟩
      obtain ⟨unique,_,relation,_⟩ := cert.method mem decodes
      rw [eq] at actual
      exact .inr ⟨r,mem,⟨(cert.members _).mpr ⟨r,mem,rfl⟩,decodes⟩,unique,relation,actual⟩
  · rw [ite_eq_right ok] at actual
    refine .inl ⟨?_,?_⟩
    · rintro _ ⟨member,decodes⟩
      obtain ⟨r,mem,rfl⟩ := (cert.members _).mp member
      exact ok ((((cert.checked _ mem).decodes i).mp decodes).1)
    · unfold reject
      rw [ite_eq_right ok]
      exact actual

end FormalEVM.Bridge.Pure
