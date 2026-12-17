import FormalEVM.IR.Auto.Batch.ProjectSymbolic

/-! Reuse the linked certificate on successful constructor calls with
    arbitrary addresses and parameters. The client image certifies that
    its actual calldata has a corresponding DSL constructor result. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
open World World.Execution DSL.Fixed ProjectNetwork
attribute [local irreducible] Creation.run

variable {σ : Type} {ctor : Constructor σ} {targets : σ → List Nat}
    {boot rt : Bytes} {others : Images} {ps : List Deploy} {c : Deploy}
    {declared : List (Nat × Address)} {a : Audit} {p : Timed.Plan}
    {slots : σ → List Nat} {safe : σ → Prop}

def Selects (ctor : Constructor σ) (targets : σ → List Nat) (ps : List Deploy) (c : Deploy) :=
  ∀ s, ctor.init ⟨c.sender.val,c.addr.val,c.now.val⟩
      (decode (ctor.inputs.flatMap Field.layout).length c.data) = .done s →
    targets s = ps.map (fun d => d.addr.val)

def Family (boot rt : Bytes) (others : Images) (ctor : Constructor σ) (targets : σ → List Nat)
    (ps : List Deploy) (c : Deploy) (declared : List (Nat × Address)) (a : Audit) : Prop :=
  let images := (boot,rt)::others
  let txs := history images ps c
  Valid images ps c → roles ps = declared → Selects ctor targets ps c →
    ProjectReplay.binds ctor targets declared txs = true ∧ Certified boot rt others declared txs a

theorem selected (cert : Timed.Verified boot rt p ctor slots safe)
    (ok : Valid ((boot,rt)::others) ps c) (selection : Selects ctor targets ps c) :
    ProjectReplay.binds ctor targets (roles ps) (history ((boot,rt)::others) ps c) = true := by
  obtain ⟨_,_,b,r,hit,_,created⟩ := ok.created c (.head _)
  simp [ok.clientIndex] at hit
  obtain ⟨rfl,rfl⟩ := hit
  obtain ⟨_,_,_,s,src,_⟩ := cert.deployed created
  have width := congrArg List.length cert.abi
  simp only [List.length_map] at width
  rw [width] at src
  exact binds ok src (selection s src)

theorem family (cert : Timed.Verified boot rt p ctor slots safe)
    (accepted : ((boot,rt)::others).all (fun i => Coverage.accepts i.2) = true)
    (rule : Valid ((boot,rt)::others) ps c → roles ps = declared →
      Applies boot rt others declared (history ((boot,rt)::others) ps c) a) :
    Family boot rt others ctor targets ps c declared a := by
  intro ok same selection
  have bind := selected cert ok selection
  have live := available ok accepted
  rw [same] at bind live
  exact ⟨bind,certify live (rule ok same)⟩

theorem active {images : Images} {i : Nat} {x : Address}
    (ok : Valid images ps c) (same : roles ps = declared) (member : (i,x) ∈ declared) :
    Bootstrap.starts i x (history images ps c) = true :=
  starts ok (same.symm ▸ member)

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
