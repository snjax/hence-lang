import Hence.IR.Auto.Routing
import Hence.IR.Auto.World

namespace Hence.IR.Auto
open EVM World.Execution

/-- Sufficient gas for the entire local call, including the selector and ABI checks.
    A static violation takes the exceptional exit regardless of the supplied gas. -/
def Affordable (c : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) (limit : Nat) :=
  (e.static = true ∧ ∀ gas, Storage.run c i e gas s = (.exception,s)) ∨
  ∃ rev data t, Finished c i e s limit rev data t

abbrev Fees := List (String × Nat)

def Costed (d : DSL.Contract) (l : Layout) (c : Bytes) (fees : Fees) : Postcondition :=
  fun m i e s => Named d l c m i e s ∧ Affordable c i e s ((fees.lookup m.name).getD 0)

variable {d : DSL.Contract} {l : Layout} {c : Bytes} {i : Input} {e : Storage.Env}
  {s t : Storage.State} {m : DSL.Method} {fees : Fees} {limit : Nat}

theorem Affordable.done {cap : Nat} {rev : Bool} {data : Bytes}
    (p : Finished c i e s cap rev data t) (le : cap ≤ limit) :
    Affordable c i e s limit := by
  obtain ⟨cost,need,charge,bound,path⟩ := p
  exact .inr ⟨rev,data,t,cost,need,charge,Nat.le_trans bound le,path⟩

theorem namedPaid (valid : d.valid = true) (found : d.method m.name = some m)
    (env : e.Valid) (good : Good d l s)
    (ok : ∃ t r, Refines d l c m i e s t r) (price : Affordable c i e s limit) :
    Named d l c m i e s ∧ Affordable c i e s limit := by
  obtain ⟨_,_,path⟩ := ok
  exact ⟨path.named valid found env good,price⟩

theorem Routed.runtime (p : Routed d l c (Costed d l c fees)) : Runtime d l c := by
  intro i e s env good
  rcases p i e s env good with h | ⟨m,mem,dec,unique,body,_⟩
  · exact .inl h
  · exact .inr ⟨m,mem,dec,unique,body⟩

def GasSpec (d : DSL.Contract) (j : State) (f : World.Frame) (fees : Fees) : Prop :=
  let i := World.Pure.input f
  ((∀ m ∈ d.methods, ¬StaticABI.Decodes m i) ∧
    Gate.Tariff j f 500 true [] (project j f.owner)) ∨
  (∃ m ∈ d.methods, StaticABI.Decodes m i ∧
    (∀ n ∈ d.methods, StaticABI.Decodes n i → m = n) ∧
    ((f.readOnly = true ∧ ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩) ∨
      ∃ rev data t, Gate.Tariff j f ((fees.lookup m.name).getD 0) rev data t))

theorem Routed.gasOf {j : State} {f : World.Frame} {P : Postcondition}
    (p : Routed d l c P) (h : WorldReady d l c j f)
    (funds : ∀ m, P m (World.Pure.input f) (World.Execution.context j f) (project j f.owner) →
      Affordable c (World.Pure.input f) (World.Execution.context j f) (project j f.owner)
        ((fees.lookup m.name).getD 0)) :
    GasSpec d j f fees := by
  rcases p (World.Pure.input f) (World.Execution.context j f) (project j f.owner)
      ⟨f.sender.isLt,f.owner.isLt,h.original⟩ h.good with
    ⟨miss,failed⟩ | ⟨a,mem,dec,uniq,body⟩
  · exact .inl ⟨miss,h.tariff failed⟩
  · refine .inr ⟨a,mem,dec,uniq,?_⟩
    rcases funds a body with ⟨ro,failed⟩ | ⟨rev,data,t,path⟩
    · exact .inl ⟨ro,fun gas =>
        localException (f := {f with gas}) h.ordinary h.installed (failed gas)⟩
    · exact .inr ⟨rev,data,t,h.tariff path⟩

theorem Routed.gas {j : State} {f : World.Frame}
    (p : Routed d l c (Costed d l c fees)) (h : WorldReady d l c j f) :
    GasSpec d j f fees :=
  p.gasOf h (fun _ body => body.2)

end Hence.IR.Auto
