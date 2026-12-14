import Transport
import FormalEVM.Proof.Binary
import FormalEVM.World.Surface

namespace FormalEVM.Bridge.Pure
open FormalEVM.EVM

variable {c : DSL.Contract} {name : String} {sig cost yes no : Nat}
    {init rt : Bytes} {m : DSL.Method}

/-- One certificate with identical DSL contract, boot image and runtime on both sides. -/
structure Single (_ : Proof.Binary c name sig init rt cost yes no m) : Prop where
  cert : Proof.Binary c name sig init rt cost yes no m
  deploy : Implements init (Proof.boot rt cost)
  call : Implements rt (Proof.quote sig m yes no)

theorem single (cert : Proof.Binary c name sig init rt cost yes no m)
    (deploy : Equivalent init) (call : Equivalent rt) : Single cert :=
  ⟨cert, deploy.certifies cert.deploy, call.certifies cert.call⟩

def SingleClassified (_ : Proof.Binary c name sig init rt cost yes no m) : Prop :=
  ∀ s : Ethereum.State, Entry rt s → ∀ fuel, gas s < fuel →
    let i := input s
    ((∀ sig, ¬ World.Surface.Decodes c sig i) ∧
      Matches s (Bill.settle ⟨no,true,[]⟩ (gas s)) (reference s fuel)) ∨
    World.Surface.Decodes c m.toSignature i ∧ World.Surface.Single c i ∧
      (∀ ctx : DSL.Context, ctx.args = World.Surface.args m.toSignature i →
        DSL.Ty.address.fits ctx.sender = true → ∀ out t,
        c.admits name ctx [] out t ↔
          out = DSL.Outcome.ofValue (Proof.output m i) ∧ t = ctx.read) ∧
      Matches s (Bill.settle (match Proof.output m i with
        | some n => ⟨yes,false,write 32 n⟩
        | none => ⟨no,true,[]⟩) (gas s)) (reference s fuel)

theorem Single.classified {cert : Proof.Binary c name sig init rt cost yes no m}
    (h : Single cert) : SingleClassified cert := by
  intro s state fuel enough i
  have actual := h.call s state fuel enough
  change Matches s ((Proof.quote sig m yes no i).settle (gas s)) _ at actual
  have member (t : DSL.Signature) : t ∈ c.abi.functions ↔ t = m.toSignature := by
    change t ∈ c.methods.map DSL.Method.toSignature ↔ _
    simp only [cert.unique,List.map_cons,List.map_nil,List.mem_singleton]
  have decodes : World.Surface.Matches m.toSignature i ↔
      i.value = 0 ∧ 68 ≤ i.data.length ∧ EVM.read 4 i.data = sig := by
    have fit (n : Nat) : DSL.Ty.uint.fits (EVM.read 32 (i.data.drop n)) = true :=
      decide_eq_true (read_lt 32 _)
    simp [World.Surface.Matches,World.Surface.args,cert.inputs,cert.selectorID,
      World.Surface.words,DSL.Signature.accepts,fit]
  unfold Proof.quote at actual
  split at actual
  next ok =>
    have matched : World.Surface.Decodes c m.toSignature i :=
      ⟨(member _).mpr rfl,decodes.mpr ok⟩
    refine .inr ⟨matched,⟨_,matched,fun t hd => ((member t).mp hd.1).symm⟩,?_,actual⟩
    intro ctx args
    unfold World.Surface.args at args
    rw [cert.inputs] at args
    exact cert.spec i ctx args
  next bad =>
    refine .inl ⟨?_,actual⟩
    rintro t ⟨mem,ok⟩
    rw [(member t).mp mem] at ok
    exact bad (decodes.mp ok)

end FormalEVM.Bridge.Pure
