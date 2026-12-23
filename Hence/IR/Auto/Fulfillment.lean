import Hence.DSL.Determinism
import Hence.IR.Auto.FrameGas

namespace Hence.DSL

theorem Contract.Determined.same {d : Contract} {entry : Method} (h : d.Determined entry)
    {name c replies u x v y} (a : d.admits name c replies u x) (b : d.admits name c replies v y) :
    u = v ∧ x = y := by
  have left := a.2.2.2
  have right := b.2.2.2
  cases found : d.method name with
  | none =>
    rw [found] at left right
    exact ⟨left.2.1.trans right.2.1.symm,left.2.2.symm.trans right.2.2⟩
  | some m =>
    rw [found] at left right
    obtain ⟨p,ran,rfl,xa⟩ := left
    obtain ⟨q,again,rfl,yb⟩ := right
    cases Option.some.inj (ran.symm.trans again)
    have mem : m ∈ d.methods := List.mem_of_find?_eq_some found
    exact ⟨rfl,h m (.tail _ mem) c replies p ran x y xa yb⟩

end Hence.DSL

namespace Hence.IR.Auto
open EVM World.Execution

/-- The concrete outcome and post-state are the unique DSL result whenever
    a decoded method receives its certified frame budget. A static violation
    remains an explicit DSL outcome at every budget. -/
def Fulfilled (d : DSL.Contract) (l : Layout) (j : State) (f : World.Frame)
    (o : Outcome) (fees : Fees) : Prop :=
  ∀ m ∈ d.methods, StaticABI.Decodes m (World.Pure.input f) →
    (fees.lookup m.name).getD 0 ≤ f.gas →
    let call := d.admits m.name (context l (project j f.owner) (World.Execution.context j f)
      m (World.Pure.input f)) []
    let after := state l (project o.pending f.owner)
    ∃ r trace entries, call ⟨r,trace⟩ after ∧ Visible d r trace entries ∧ WorldReply d j f o m r entries ∧
      ∀ out next, call out next → out = ⟨r,trace⟩ ∧ next = after

theorem GasSpec.notShort {d j f fees o m}
    (gas : GasSpec d j f fees) (exec : run j f = some o) (mem : m ∈ d.methods)
    (dec : StaticABI.Decodes m (World.Pure.input f)) (enough : (fees.lookup m.name).getD 0 ≤ f.gas) :
    ¬ Short j f o := by
  rintro ⟨fault,g,later,_,ran,b,win⟩
  rcases gas with ⟨miss,_⟩ | ⟨a,_,_,only,price⟩
  · exact False.elim (miss m mem dec)
  cases only m mem dec
  rcases price with ⟨_,all⟩ | ⟨rev,data,s,_,need,_,bound,all⟩
  · cases Option.some.inj (ran.symm.trans (all g))
    rcases win with h | h <;> contradiction
  · have actual := all f.gas
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans bound enough))] at actual
    cases Option.some.inj (exec.symm.trans actual)
    cases rev <;> contradiction

theorem fulfill {d l j f o fees entry}
    (unique : DSL.Contract.Determined d entry) (gas : GasSpec d j f fees)
    (exec : run j f = some o) (receipt : Explains d l j f o) :
    Fulfilled d l j f o fees := by
  intro m mem dec enough
  have funded := gas.notShort exec mem dec enough
  rcases gas with ⟨miss,_⟩ | ⟨a,_,_,only,price⟩
  · exact False.elim (miss m mem dec)
  cases only m mem dec
  rcases receipt with short | ⟨miss,_⟩ | ⟨n,member,access,r,t,e,adm,logs,reply⟩
  · exact (funded short).elim
  · exact False.elim (miss _ mem dec)
  · cases only n member access
    exact ⟨r,t,e,adm,logs,reply,fun _ _ ok => unique.same ok adm⟩

end Hence.IR.Auto
