import Hence.IR.Auto.Extension
import Hence.IR.Auto.Relation.Runtime

/-! World semantics for indexed storage. The extra failure is an explicit resource
    condition on an admitted result. It is independent of the frame gas threshold. -/
namespace Hence.IR.Auto.Relation
open EVM World.Execution

def WorldSpecWith (frame : Storage.State → Storage.State → DSL.State → Prop)
    (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (j : State) (f : World.Frame) : Prop :=
  let i := World.Pure.input f
  let e := World.Execution.context j f
  let s := project j f.owner
  ((∀ m ∈ d.methods, ¬StaticABI.Decodes m i) ∧ Gate.Tariff j f 500 true [] s) ∨
  ∃ m ∈ d.methods, StaticABI.Decodes m i ∧
    (∀ n ∈ d.methods, StaticABI.Decodes n i → m = n) ∧
    ((∃ r t entries, Admitted d l name m i e s r (decode l name t) entries ∧
      Sound d l name cap t ∧ WorldSettles j f m r t d.errors entries ∧
      frame s t (decode l name t)) ∨
    (∃ n b entries bound, Admitted d l name m i e s (.success n) b entries ∧
      Required cap name s b ∧ f.readOnly = false ∧ Gate.Tariff j f bound true [] s))

def WorldSpec (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat) :=
  WorldSpecWith (Writes cap name) d l name cap

theorem world {frame} {d : DSL.Contract} {l : Layout} {name : String} {cap : Nat}
    {code : Bytes} {j : State} {f : World.Frame}
    (cert : Routed d l code (PostWith frame d l name cap code))
    (tails : Extension.Transparent d code) (h : WorldReady d l code j f)
    (ok : Sound d l name cap (project j f.owner)) :
    WorldSpecWith frame d l name cap j f ∧ Extension.SameReceipt d j f := by
  rcases cert (World.Pure.input f) (World.Execution.context j f) (project j f.owner)
      ⟨f.sender.isLt,f.owner.isLt,h.original⟩ h.good with
    ⟨miss,b⟩ | ⟨a,mem,dec,uniq,proof⟩
  · exact ⟨.inl ⟨miss,h.tariff b⟩,fun m hm hd => (miss m hm hd).elim⟩
  refine ⟨.inr ⟨a,mem,dec,uniq,?_⟩,tails.receiptOf h ?_⟩
  · rcases proof ok with ⟨r,t,entries,admit,valid,paid,frame⟩ | ⟨n,b,entries,bound,admit,full,ro,paid⟩
    · exact .inl ⟨r,t,entries,admit,valid,h.settles paid,frame⟩
    · exact .inr ⟨n,b,entries,bound,admit,full,ro,h.tariff paid⟩
  intro _ _ _
  unfold localRun
  rw [h.installed]
  rcases proof ok with ⟨_,_,_,_,_,paid,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩
  · exact Extension.settled paid f.gas
  rw [Storage.run,all]; split <;> simp

end Hence.IR.Auto.Relation
