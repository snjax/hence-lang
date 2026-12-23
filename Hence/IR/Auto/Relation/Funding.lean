import Hence.IR.Auto.Relation.World
import Hence.IR.Auto.Fulfillment

/-! The router keeps its indexed source proof while the budget is checked on every exit.
    A full registry is a distinct resource failure with a successful DSL witness. -/
namespace Hence.IR.Auto.Relation
open EVM World.Execution

def Costed (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (c : Bytes) (fees : Fees) (post : Postcondition) : Postcondition :=
  fun m i e s => Sound d l name cap s →
    post m i e s ∧ Affordable c i e s ((fees.lookup m.name).getD 0)

variable {d : DSL.Contract} {l : Layout} {name : String} {cap : Nat} {c : Bytes}
    {fees : Fees} {frame} {j : State} {f : World.Frame}

theorem unpriced (paid : Routed d l c (Costed d l name cap c fees (PostWith frame d l name cap c))) :
    Routed d l c (PostWith frame d l name cap c) := by
  intro i e s env good
  rcases paid i e s env good with miss | ⟨m,mem,dec,unique,body⟩
  · exact .inl miss
  exact .inr ⟨m,mem,dec,unique,fun sound => (body sound).1 sound⟩

theorem tariff {post} (paid : Routed d l c (Costed d l name cap c fees post))
    (h : WorldReady d l c j f) (ok : Sound d l name cap (project j f.owner)) :
    GasSpec d j f fees :=
  paid.gasOf h (fun _ body => (body ok).2)

def Fulfilled (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (j : State) (f : World.Frame) (o : Outcome) (fees : Fees) : Prop :=
  ∀ m ∈ d.methods, StaticABI.Decodes m (World.Pure.input f) →
    (fees.lookup m.name).getD 0 ≤ f.gas →
    let s := project j f.owner
    let call := d.admits m.name (input l name s (World.Execution.context j f) m (World.Pure.input f)) []
    let after := decode l name (project o.pending f.owner)
    ∃ r trace entries b, call ⟨r,trace⟩ b ∧ Visible d r trace entries ∧
      (∀ out next, call out next → out = ⟨r,trace⟩ ∧ next = b) ∧
      ((b = after ∧ WorldReply d j f o m r entries) ∨
       ((∃ n, r = .success n) ∧ Required cap name s b ∧ f.readOnly = false ∧
        o.exit = .reverted [] ∧ o.pending = j))

theorem fulfill {entry o} (unique : DSL.Contract.Determined d entry)
    (gas : GasSpec d j f fees) (spec : WorldSpecWith frame d l name cap j f)
    (exec : run j f = some o) : Fulfilled d l name cap j f o fees := by
  intro m mem dec enough
  have funded := gas.notShort exec mem dec enough
  rcases spec with ⟨miss,_⟩ | ⟨a,_,_,only,body⟩
  · exact (miss m mem dec).elim
  cases only m mem dec
  rcases body with ⟨r,t,entries,⟨trace,adm,logs⟩,_,result,_⟩ |
    ⟨n,b,entries,bound,⟨trace,adm,logs⟩,full,write,path⟩
  · obtain ⟨same,reply⟩ := (result.replied exec).resolve_left funded
    exact ⟨r,trace,entries,_,adm,logs,fun _ _ ok => unique.same ok adm,
      .inl ⟨congrArg (decode l name) same.symm,reply⟩⟩
  · have hit := (tariffResult path exec).resolve_left funded
    obtain ⟨_,_,_,_,all⟩ := path
    have eq := Option.some.inj (exec.symm.trans (all f.gas))
    rw [patch_project] at eq
    refine ⟨_,trace,entries,b,adm,logs,fun _ _ ok => unique.same ok adm,
      .inr ⟨⟨n,rfl⟩,full,write,hit.2,?_⟩⟩
    split at eq <;> rw [eq] <;> rfl

end Hence.IR.Auto.Relation
