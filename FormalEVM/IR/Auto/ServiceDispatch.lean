import FormalEVM.IR.Auto.ServiceAdmissionPath

/-! Turn heterogeneous method tables into an exhaustive split on arbitrary
    calldata. The compiler supplies the roles, but never the public ABI. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open EVM DSL.Service ServiceRoute

variable {ρ : Type} {raw : List Nat} {deps : Imports} {code : Bytes}
  {q : Bucket.Plan} {ts : Targets} {receiver : Nat} {roles : List ρ}
  {describe : ρ → Endpoint}

def aligned (raw : List Nat) (deps : Imports) (roles : List ρ) (describe : ρ → Endpoint) : Bool :=
  match parse raw deps with
  | .error _ => false
  | .ok p => decide ((roles.map describe).Perm p.endpoints)

def Dispatch (raw : List Nat) (deps : Imports) (code : Bytes) (q : Bucket.Plan) (ts : Targets)
    (receiver : Nat) (roles : List ρ) (describe : ρ → Endpoint) : Prop :=
  ∀ {p : Program}, Translation raw deps p →
    (roles.map describe).Perm p.endpoints ∧
    ∀ i : Input,
      route p i = (.invalid,[]) ∨
      (i.data = [] ∧ route p i = (.empty,[]) ∧
        Path code i ⟨5,[],[]⟩ (GatedBucket.cost q i) ⟨receiver,[Region.sig i],[]⟩) ∨
      ∃ r ∈ roles, ∃ args,
        let e := describe r
        route p i = (.named e.name,args) ∧ 4 ≤ i.data.length ∧
        Region.sig i = tag e ∧ decode e.types ((i.data.drop 4).map UInt8.toNat) = some args ∧
        (∀ s ∈ roles, Region.sig i = tag (describe s) → s = r) ∧
        GatedBucket.target q i = (arm ts e).pc ∧
        Path code i ⟨5,[],[]⟩ (GatedBucket.cost q i) ⟨(arm ts e).pc,[tag e],[]⟩

-- Abstract over both functions so uniqueness never reduces a hash or a parser.
private theorem distinctRoles {xs : List ρ} {β : Type} {fn : ρ → β} {tagOf : β → Nat}
    (keys : ((xs.map fn).map tagOf).Nodup) {a : ρ} (ha : a ∈ xs)
    {sig : Nat} (h : sig = tagOf (fn a)) : ∀ b ∈ xs, sig = tagOf (fn b) → b = a := by
  intro b hb same
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
  have ii : i < ((xs.map fn).map tagOf).length := by simpa
  have jj : j < ((xs.map fn).map tagOf).length := by simpa
  have : i = j := (keys.getElem_inj (hi := ii) (hj := jj)).mp (by simpa using same.symm.trans h)
  subst j
  rfl

attribute [local irreducible] tag arm route parse Region.sig GatedBucket.target Program.endpoints EVM.methodID
theorem Certificate.dispatch (h : Certificate raw deps code q ts receiver)
    (total : aligned raw deps roles describe = true) : Dispatch raw deps code q ts receiver roles describe := by
  intro p src
  obtain ⟨s,hs,valid,_,_,_,link⟩ := h.elaborated
  cases Translation.unique src hs
  unfold aligned at total
  rw [translated src] at total
  have all : (roles.map describe).Perm p.endpoints := of_decide_eq_true total
  refine ⟨all,?_⟩
  intro i
  cases picked : Bucket.select q i with
  | none =>
    by_cases zero : i.data = []
    · exact .inr (.inl ⟨zero,empty zero,GatedBucket.empty h.checked h.enabled (by simp [zero])⟩)
    exact .inl (GatedService.miss h.checked link picked zero).1
  | some m =>
    obtain ⟨seen,sel⟩ := (GatedBucket.selected h.checked).mp picked
    obtain ⟨e,mem,same⟩ := link.endpoint seen
    have hit : Region.sig i = tag e := sel.trans same.symm
    have full := GatedBucket.longEnough h.checked picked
    cases dec : decode e.types ((i.data.drop 4).map UInt8.toNat) with
    | none => exact .inl ((GatedService.malformed_iff (i := i) h.checked link mem picked same.symm).mpr dec)
    | some args =>
      have spec : route p i = (.named e.name,args) :=
        (named_iff (i := i) (args := args) valid (GatedService.distinct h.checked link) mem).mpr ⟨full,hit,dec⟩
      have path := h.endpoint src mem i hit
      obtain ⟨r,member,desc⟩ := List.mem_map.mp (all.mem_iff.mpr mem)
      subst e
      have keys := (all.map tag).nodup_iff.mpr (GatedService.distinct h.checked link)
      have uniq := distinctRoles keys member hit
      exact Or.inr (Or.inr ⟨r,member,args,spec,full,hit,dec,uniq,path⟩)

end FormalEVM.IR.Auto.ServiceReplay
