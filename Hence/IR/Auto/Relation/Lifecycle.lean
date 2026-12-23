import Hence.IR.Auto.Relation.World
import Hence.IR.Auto.Footprint
import Hence.Proof.Activate
import Hence.World.Series
import Hence.DSL.Property

/-! Lift a routed indexed-storage certificate to the interpreter's whole call series.
The implementation supplies the write policy. No enumeration of address pairs is needed. -/
namespace Hence.IR.Auto.Relation.Lifecycle
open World World.Execution Proof.Account
abbrev Policy := EVM.Storage.State → EVM.Storage.State → DSL.State → Prop
variable {d : DSL.Contract} {l : Layout} {name : String} {cap : Nat} {c : EVM.Bytes}
    {j : State} {f : World.Frame} {F : Policy} {a : Address} {first : DSL.State}

def Linked (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat) (c : EVM.Bytes)
    (a : Address) (first : DSL.State) (j : State) (x : DSL.State) : Prop :=
  Calls.precompile a = false ∧ j.ledger.code a = c ∧
  (∀ k, k < EVM.modulus → j.ledger.state.original a k < EVM.modulus) ∧
  Sound d l name cap (project j a) ∧ decode l name (project j a) = x ∧
  DSL.Property.History d first x

def Step (F : Policy) (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (j : State) (x : DSL.State) (f : World.Frame) (o : Outcome) (y : DSL.State) : Prop :=
  WorldSpecWith F d l name cap j f ∧ Extension.SameReceipt d j f ∧ o.observed = [] ∧
  (o.exit.success = false → o.pending = j ∧ x = y)

def All (F : Policy) (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat) (c : EVM.Bytes)
    (a : Address) (j : State) (first : DSL.State) : Prop :=
  let linked := Linked d l name cap c a first
  ∀ calls : List Invocation, (∀ i ∈ calls, i.frame.owner = a ∧ i.frame.codeAt = a) →
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Execution.Explains linked (Step F d l name cap) calls j first receipts final last ∧
      linked final last

private def Progress (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (c : EVM.Bytes) (first : DSL.State) (j : State) (f : World.Frame) :=
  ∃ o y, run j f = some o ∧ o.observed = [] ∧
    (o.exit.success = false → o.pending = j ∧ decode l name (project j f.owner) = y) ∧
    Linked d l name cap c f.owner first o.pending y

private theorem revert {limit data}
    (pre : Linked d l name cap c f.owner first j (decode l name (project j f.owner)))
    (path : Gate.Tariff j f limit true data (project j f.owner)) :
    Progress d l name cap c first j f := by
  obtain ⟨_,_,_,_,out⟩ := path.current
  rw [patch_project] at out
  split at out <;> exact ⟨_,_,out,rfl,fun _ => ⟨rfl,rfl⟩,pre⟩

private theorem progress
    (pre : Linked d l name cap c f.owner first j (decode l name (project j f.owner)))
    (spec : WorldSpecWith F d l name cap j f) : Progress d l name cap c first j f := by
  rcases spec with ⟨_,miss⟩ | ⟨m,_,_,_,⟨r,t,_,⟨_,plan,_⟩,valid,path,_⟩ | ⟨_,_,_,_,_,_,_,full⟩⟩
  · exact revert pre miss
  · cases r with
    | failure err =>
      cases err with
      | staticViolation => exact ⟨_,_,path.2.2 f.gas,rfl,fun _ => ⟨rfl,rfl⟩,pre⟩
      | empty => exact revert pre path.2.choose_spec
      | typed _ _ =>
        obtain ⟨_,_,_,_,_,bill⟩ := path
        exact revert pre bill
    | success n =>
      obtain ⟨_,_,_,bill⟩ := path
      obtain ⟨_,_,_,_,out⟩ := bill.current
      split at out
      · exact ⟨_,_,out,rfl,fun _ => ⟨rfl,rfl⟩,pre⟩
      obtain ⟨ordinary,code,orig,_,_,past⟩ := pre
      refine ⟨_,decode l name t,out,rfl,fun h => by contradiction,ordinary,code,orig,?_,?_,.next past plan⟩
      · simpa only [project_patch] using valid
      · rw [project_patch]
  · exact revert pre full

theorem histories (rt : Routed d l c (PostWith F d l name cap c)) (plan : StorageMap d l)
    (ext : Extension.Transparent d c) (pre : Linked d l name cap c a first j first) :
    All F d l name cap c a j first := by
  intro calls same
  refine explainSeries (allowed := fun f => f.owner = a ∧ f.codeAt = a) ?_ ?_ pre same
  · rintro s z ⟨ordinary,code,_,valid,eq,past⟩ op
    have reset := valid.same (t := project (op.enter s) a) rfl (plan.stable.same rfl)
    exact ⟨ordinary,code,valid.ordinary.1,reset.2,reset.1.trans eq,past⟩
  · rintro s z frame linked ⟨own,img⟩
    subst a
    obtain ⟨ordinary,code,orig,valid,rfl,past⟩ := linked
    have start : WorldReady d l c s frame := ⟨by rw [img]; exact ordinary,
      by rw [img]; exact code,orig,valid.ordinary⟩
    obtain ⟨spec,tail⟩ := world rt ext start valid
    obtain ⟨o,y,ran,localOnly,rollback,next⟩ :=
      progress (c := c) ⟨ordinary,code,orig,valid,rfl,past⟩ spec
    exact ⟨_,_,ran,⟨spec,tail,localOnly,rollback⟩,next⟩

variable {init : EVM.Bytes}

def Starts (F : Policy) (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (init c : EVM.Bytes) (creator target : Address) (ledger : Calls.Ledger Accounts)
    (access : EVM.Deployment.AccessList) (initial : DSL.State → Prop) : Prop :=
  ∃ bound, ∀ gas ≥ bound, ∃ s paid,
    EVM.Deployment.run init creator.val target.val 0 gas access = .created c s paid ∧
    launch init ledger creator target gas access = some (publish ledger target c s) ∧
    initial (decode l name s) ∧
    All F d l name cap c target (publish ledger target c s) (decode l name s)

theorem starts {ledger access} {creator : Address} {s : EVM.Storage.State} {paid : Nat}
    {initial : DSL.State → Prop}
    (rt : Routed d l c (PostWith F d l name cap c)) (plan : StorageMap d l)
    (ext : Extension.Transparent d c)
    (ordinary : Calls.precompile a = false) (free : vacant ledger a)
    (ok : ∀ gas ≥ paid, EVM.Deployment.run init creator.val a.val 0 gas access = .created c s paid)
    (first : initial (decode l name s) ∧ Sound d l name cap s) :
    Starts F d l name cap init c creator a ledger access initial := by
  refine ⟨paid,fun gas enough => ⟨_,_,ok gas enough,?_,first.1,histories rt plan ext ?_⟩⟩
  · rw [launch,ite_eq_left free,ok gas enough]
  have same : (project (publish ledger a c s) a).current = s.current := by simp [project,publish]
  have reset := first.2.same same (plan.stable.same same)
  exact ⟨ordinary,by simp [publish],reset.2.ordinary.1,reset.2,reset.1,.nil⟩

def Plain (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat) (init c : EVM.Bytes) :=
  ∀ creator target ledger access, Calls.precompile target = false → vacant ledger target →
    Starts (Writes cap name) d l name cap init c creator target ledger access
      (fun x => d.initializes creator.val [] {result := .success 0} x)

theorem plain {raw xs} (v : Verified raw d l name cap xs init c) (plan : StorageMap d l)
    (ext : Extension.Transparent d c) : Plain d l name cap init c := by
  intro creator target ledger access ordinary free
  let s := EVM.Deployment.initial target.val access
  let base := EVM.Deployment.base init + EVM.Deployment.accessFee access
  let paid := base + xs.cost (Auto.slot l) init c creator.val s + EVM.Deployment.deposit c
  refine starts (paid := paid) v.runtime plan ext ordinary free ?_ (v.initializes creator.val target.val access creator.isLt)
  intro gas enough
  rw [v.creation,Genesis.receipt,ite_eq_left rfl,EVM.Deployment.install]
  have le : base ≤ gas := Nat.le_trans (by unfold paid; omega) enough
  exact (ite_eq_right (Nat.not_lt.mpr le)).trans (ite_eq_right (Nat.not_lt.mpr enough))

end Hence.IR.Auto.Relation.Lifecycle
