import Hence.IR.Auto.MigrationCalls
import Hence.IR.Auto.Relation.World
import Hence.IR.Auto.Relation.MigrationRuntime

/-! Ordinary proxy calls for a checked implementation. The exact deployed
    images and selected epoch bind each World receipt to its source. -/
namespace Hence.IR.Auto.Relation
open World World.Execution Proof.Account
attribute [local irreducible] run eval drive
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

def Epoch (a : DSL.Contract) (l : Layout) (name : String) (cap : Nat) (v : Bool)
    (s : EVM.Storage.State) := Sound a l name cap s ∧ s.current Proxy.tag = v.toNat

private def Replied (P : EVM.Storage.State → Prop) (j : State) (f : World.Frame) :=
  ∃ o, run j f = some o ∧ (Calls.data o.exit).length ≤ 100 ∧ P (project o.pending f.owner)

private theorem tariff {j : State} {f : World.Frame} {P : EVM.Storage.State → Prop}
    {t k rev data} (h : Gate.Tariff j f k rev data t) (short : data.length ≤ 100)
    (before : P (project j f.owner)) (after : P t) : Replied P j f := by
  obtain ⟨_,_,_,_,out⟩ := h.current
  split at out
  · exact ⟨_,out,by exact Nat.zero_le _,before⟩
  refine ⟨_,out,?_,?_⟩
  · cases rev <;> exact short
  · simpa only [project_patch] using after

private theorem replies {F a l name cap j f v} (frame : ProtectsFrame F a l name cap)
    (h : WorldSpecWith F a l name cap j f) (isolated : Migration.Isolated a l)
    (valid : Epoch a l name cap v (project j f.owner)) : Replied (Epoch a l name cap v) j f := by
  rcases h with ⟨_,b⟩ | ⟨m,_,_,_,⟨r,t,entries,_,ok,path,writes⟩ | ⟨_,_,_,_,_,_,_,b⟩⟩
  · exact tariff b (by decide) valid valid
  · cases r with
    | success n =>
      obtain ⟨_,_,_,b⟩ := path
      refine tariff b (by unfold response; split <;> simp) valid ⟨ok,?_⟩
      have le := ok.registry.allowed
      exact (frame writes ok _ (by unfold slot Proxy.tag EVM.modulus capacity at *; omega)).trans valid.2
    | failure err =>
      cases err with
      | staticViolation => exact ⟨_,path.2.2 f.gas,by exact Nat.zero_le _,valid⟩
      | empty =>
        obtain ⟨_,_,b⟩ := path
        exact tariff b (by decide) valid valid
      | typed z args =>
        obtain ⟨_,ty,_,mem,arity,b⟩ := path
        exact tariff b (Migration.boundedPayload isolated mem arity) valid valid
  · exact tariff b (by decide) valid valid

/-- A fixed configuration and deployed image, reusable across all transaction boundaries. -/
def Routes (d : Proxy.Config) (a : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (v : Bool) (rt proxy : EVM.Bytes) (F : EVM.Storage.State → EVM.Storage.State → DSL.State → Prop) :=
    ∀ j f, WorldReady a l proxy j f → Epoch a l name cap v (project j f.owner) →
      j.ledger.code (if v then d.second else d.first) = rt → EVM.read 4 f.data ≠ Proxy.selector →
      ∃ r, ProxyJournal.route d j f = some r ∧ run j f = some (r.result d j f) ∧
        Epoch a l name cap v (project (r.result d j f).pending f.owner) ∧
        WorldReady a l rt (Proxy.ticket d j f).entry (Proxy.child d j f) ∧
        (project (Proxy.ticket d j f).entry f.owner).current = (project j f.owner).current ∧
        state l (project (Proxy.ticket d j f).entry f.owner) = state l (project j f.owner) ∧
        ∀ o, r = .delegated o →
          let i := (Proxy.ticket d j f).entry
          let g := Proxy.child d j f
          run i g = some o ∧ WorldSpecWith F a l name cap i g ∧ Extension.SameReceipt a i g

/-- Every non-administrative input has a proxy result and preserves the active
    epoch. For a delegated call the exact child receipt satisfies the indexed
    World specification, including table exhaustion and trailing calldata. -/
def DelegatesWith (factory : Bool) (F : EVM.Storage.State → EVM.Storage.State → DSL.State → Prop)
    (raw : List Nat) (l : Layout) (name : String) (cap : Nat) (v : Bool)
    (rt proxy : EVM.Bytes) (admin first second : Address) :=
  ∃ (d : Proxy.Recode.Image) (a : DSL.Contract), d.runtime = proxy ∧
    d.toConfig = ⟨admin,first,second,true⟩ ∧ Version.decoded factory raw = some ⟨a,[]⟩ ∧
    Routes d a l name cap v rt proxy F

theorem delegatesWith {factory F a l name cap raw rt v}
    (d : Proxy.Recode.Image)
    (src : Version.decoded factory raw = some ⟨a,[]⟩)
    (frame : ProtectsFrame F a l name cap) (cert : Routed a l rt (PostWith F a l name cap rt))
    (tails : Extension.Transparent a rt) (iso : Migration.Isolated a l)
    (stable : Durable l) (wide : d.wide = true)
    (normal : Calls.precompile (if v then d.second else d.first) = false) :
    DelegatesWith factory F raw l name cap v rt d.runtime d.admin d.first d.second := by
  refine ⟨d,a,rfl,?_,src,?_⟩
  · rw [← wide]
  intro j f h typed impl miss
  refine Migration.ordinaryWith (d := d) (j := j) (f := f) (a := a) (l := l) (rt := rt) (v := v)
    (P := Epoch a l name cap v) (Q := fun i g o =>
      run i g = some o ∧ WorldSpecWith F a l name cap i g ∧ Extension.SameReceipt a i g)
    h.installed h.ordinary wide miss typed h.good typed.2 impl normal h.original stable ?_
  intro i g child own current
  have copied : (project i g.owner).current = (project j f.owner).current := by rw [own,current]
  have ok := (typed.1.same copied (stable.same copied)).2
  have spec := world cert tails child ok
  obtain ⟨o,exec,bound,post⟩ := replies frame spec.1 iso ⟨ok,(congrFun copied _).trans typed.2⟩
  rw [own] at post
  exact ⟨o,exec,bound,post,exec,spec⟩

def Delegates (raw : List Nat) (l : Layout) (name : String) (cap : Nat) :=
  DelegatesWith false (Writes cap name) raw l name cap

theorem Verified.delegates {a l name cap raw init rt v}
    (d : Proxy.Recode.Image)
    (cert : Verified raw a l name cap ⟨[],[],[]⟩ init rt)
    (tails : Extension.Transparent a rt) (iso : Migration.Isolated a l)
    (stable : Durable l) (wide : d.wide = true)
    (normal : Calls.precompile (if v then d.second else d.first) = false) :
    Delegates raw l name cap v rt d.runtime d.admin d.first d.second := by
  exact delegatesWith d cert.source.decoded protectsPlain cert.runtime tails iso stable wide normal

end Hence.IR.Auto.Relation
