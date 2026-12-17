import FormalEVM.IR.Auto.Batch.MixedTokens
import FormalEVM.IR.Auto.Batch.RoleAssets
import FormalEVM.IR.Auto.Batch.TypedResult

/-! Apply an existing catalog of proved single-frame implementations to all
    direct and nested visits after any transaction boundary. Only the inputs
    select the profile. The physical answers, gas, logs and rollback are
    derived from actual executions, including children of reverted parents. -/
namespace FormalEVM.IR.Auto.Batch
open World World.Execution DSL.Fixed Surface

namespace Leaf

def matchesHeader (h : Header) (f : Frame) : Bool :=
  let i := Pure.input f
  decide (i.value = 0 ∧ 4 + 32*h.layout.length ≤ i.data.length ∧
    Region.sig i = EVM.methodID h.canonical ∧ h.accepts (params h i) = true)

/-- ABI eligibility may be restricted to a proved domain of physical keys.
Only the decoded header and actual frame can influence this decision. -/
abbrev Filter := Header → Frame → Bool

def unrestricted : Filter := fun _ _ => true

def Profile.Checked {Scope} (p : Profile Scope) (permit : Filter) (h : Header) :=
  ∀ j f, permit h f = true → p.response h j f

structure Catalog (Scope : Type) where
  profile : Profile Scope
  fixed : List Header
  stable : profile.Persistent
  permit : Filter
  implemented : ∀ h ∈ fixed, profile.Checked permit h
  special : List (Special profile)

variable {Scope : Type}

def Catalog.entries (c : Catalog Scope) := c.fixed ++ c.special.map (·.entry)

def Catalog.response (c : Catalog Scope) (h : Header) (ctx : DSL.Context)
    (ans : Result) (out : Nat → Bytes) :=
  (h ∈ c.fixed ∧ out = c.profile.output ∧ c.profile.spec.admits h.name ctx [] ans.1 ans.2) ∨
  ∃ r ∈ c.special, r.entry = h ∧ r.abi.admits c.profile.spec h ctx ans out

def Catalog.admits (c : Catalog Scope) (f : Frame) :=
  c.entries.any fun h => matchesHeader h f && c.permit h f

def Catalog.covers (c : Catalog Scope) (token : Address) (fs : List Frame) :=
  fs.all fun f => decide (f.owner = token → c.admits f = true)

def Catalog.applied (c : Catalog Scope) (live : Scope) (j : State) (f : Frame)
    (o : Outcome) (s t : DSL.State) :=
  let p := c.profile
  ∃ h ∈ c.entries, matchesHeader h f = true ∧ c.permit h f = true ∧ ∃ ans out,
    c.response h {sender := f.sender.val, args := params h (Pure.input f), read := s, static := f.readOnly} ans out ∧
    Summary (p.repr live) (p.events (context j f) (project j f.owner))
      out p.cap j f s ans o ∧ t = if o.exit.success then ans.2 else s

def Catalog.peer (c : Catalog Scope) (token : Address) (live : Scope) : LeafSpec DSL.State where
  target := token
  accepts f := c.admits f = true
  ready j s := Calls.precompile token = false ∧ j.ledger.code token = c.profile.code ∧
    c.profile.repr live s (project j token)
  post := c.applied live
  transport := by
    rintro j k s ⟨n,image,rep⟩ code slots
    exact ⟨n,code.trans image,c.stable rep slots⟩
  certify := by
    rintro j f a s ⟨n,image,rep⟩ own atCode scope _ actual
    obtain ⟨h,m,hit⟩ := List.any_eq_true.mp scope
    obtain ⟨hit,permitted⟩ := Bool.and_eq_true _ _ |>.mp hit
    have ok := hit
    simp only [matchesHeader,decide_eq_true_eq] at ok
    obtain ⟨zero,size,tag,clean⟩ := ok
    have pre : c.profile.repr live s (project j f.owner) := by rw [own]; exact rep
    have realized : ∃ ans out, c.response h
        {sender := f.sender.val, args := params h (Pure.input f), read := s, static := f.readOnly} ans out ∧
        Receipt (c.profile.repr live) (c.profile.events (context j f) (project j f.owner))
          out c.profile.cap j f s ans := by
      rcases List.mem_append.mp m with mem | mem
      · obtain ⟨ans,adm,bill⟩ := c.implemented h mem j f permitted (atCode ▸ n) (atCode ▸ image)
          zero size tag clean live s pre
        exact ⟨_,_,.inl ⟨mem,rfl,adm⟩,bill⟩
      · obtain ⟨r,row,rfl⟩ := List.mem_map.mp mem
        obtain ⟨ans,out,adm,bill⟩ := r.checked j f (atCode ▸ n) (atCode ▸ image)
          zero size tag clean live s pre
        exact ⟨_,_,.inr ⟨r,row,rfl,adm⟩,bill⟩
    obtain ⟨ans,out,adm,bill⟩ := realized
    obtain ⟨o,ran,summary⟩ := bill.exec pre
    cases actual.eq_of_run ran
    refine ⟨summary.leaf,(if a.exit.success then ans.2 else s),⟨h,m,hit,permitted,ans,out,adm,summary,rfl⟩,n,?_,?_⟩
    · rw [summary.isolated]; exact image
    · rw [← own]; exact summary.post

end Leaf

namespace ProjectReplay

/-- Split the *actual* execution at the selected boundary, keeping the
    invariant at that point even if the next call reverts. -/
private theorem splitAt {α : Type} {r : State → α → Prop}
    {step : State → α → Frame → Outcome → α → Prop} {before after : List Invocation}
    {entry final : State} {s t : α} {rs : List Outcome}
    (h : Explains r step (before ++ after) entry s rs final t) :
    ∃ head mid tail b, series before entry = some (head,mid) ∧
      series after mid = some (tail,final) ∧ rs = head ++ tail ∧ r mid b := by
  induction before generalizing entry s rs with
  | nil =>
    have whole : series after entry = some (rs,final) := by
      simp only [List.nil_append] at h
      induction h with
      | nil => rfl
      | cons _ _ ran _ _ ih => simp [series,ran,ih]
    exact ⟨[],entry,rs,s,rfl,whole,rfl,by cases h <;> assumption⟩
  | cons i rest ih =>
    cases h with
    | cons _ _ ran _ more =>
      obtain ⟨head,mid,tail,b,pre,post,rfl,linked⟩ := ih more
      exact ⟨_ :: head,mid,tail,b,by simp [series,ran,pre],post,rfl,linked⟩

variable {Scope : Type}

def sampledVisits (txs : List Transaction) (skip : Nat) (token : Address) :=
  (samples (txs.drop skip)).filter fun f => decide (f.owner = token)

def installed (init rt : Bytes) (peers : Images) (txs : List Transaction)
    (token : Address) (c : Leaf.Catalog Scope) :=
  (locate ((init,rt) :: peers) txs).any fun d =>
    decide (token ≠ d.request.addr ∧ Calls.precompile token = false ∧
      d.peers.code token = c.profile.code)

/-- A mixed prefix can perform the auxiliary initialization of a role.
    The admitted suffix has arbitrary length. A represented starting state
    and eligible calls are explicit conditions, not trusted answers. -/
def ProfileAccounting (init rt : Bytes) (peers : Images) (txs : List Transaction)
    (roots : List Root) (token : Address) (c : Leaf.Catalog Scope) :=
  ∃ d s fee, locate ((init,rt) :: peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    ∀ (op : Opening) (before after : List Invocation),
      (∀ i ∈ before ++ after, Allowed roots d.request.addr i.frame) →
      let entry := Creation.activate d.request.addr rt s d.peers op
      ∃ head mid tail final, series (before ++ after) entry = some (head ++ tail,final) ∧
        series before entry = some (head,mid) ∧ series after mid = some (tail,final) ∧
        mid.ledger.code token = c.profile.code ∧
        (c.covers token (frames after tail) = true → ∀ (live : Scope) (s : DSL.State),
          c.profile.repr live s (project mid token) →
          let l := c.peer token live
          ∃ t, Explains l.ready (RootEffect l) after mid s tail final t ∧ l.ready final t)

theorem profileAccounting {σ : Type} {init rt : Bytes} {plan : Timed.Plan}
    {ctor : DSL.Fixed.Constructor σ} {encode targets : σ → List Nat} {inv : σ → Prop}
    {router : Bucket.Plan} {ds : List (DSL.Fixed.Endpoint σ)}
    {groups : List (Coverage.Group σ)} {ready : σ → EVM.Storage.State → Prop}
    {codes : List Bytes} {P : FrameProof.Remote.EffectLaw} {peers : Images}
    {txs : List Transaction} {roots : List Root} {token : Address} {c : Leaf.Catalog Scope}
    (base : MixedFromActivation init rt plan ctor encode inv router ds groups ready targets codes P peers txs roots)
    (checked : installed init rt peers txs token c = true) :
    ProfileAccounting init rt peers txs roots token c := by
  obtain ⟨d,s,fee,a,found,created,_,_,seriesOk⟩ := base
  simp only [installed,found,Option.any,decide_eq_true_eq] at checked
  obtain ⟨ne,native,image⟩ := checked
  refine ⟨d,s,fee,found,created,?_⟩
  intro op before after allowed
  obtain ⟨rs,final,_,ran,whole,_⟩ := seriesOk op (before ++ after) allowed
  obtain ⟨head,mid,tail,_,pre,post,rfl,linked⟩ := splitAt whole
  obtain ⟨code,_⟩ := Creation.others (code := rt) (s := s) (peers := d.peers) (opening := op) ne
  have atMid := (congrFun linked.2.1 token).trans (code.trans image)
  refine ⟨head,mid,tail,final,ran,pre,post,atMid,?_⟩
  intro covered live start rep
  refine accountSeries (c.peer token live) post (fun i h =>
    (allowed i (List.mem_append_right _ h)).1) ⟨native,atMid,rep⟩ ?_
  simp only [Leaf.Catalog.covers,List.all_eq_true,decide_eq_true_eq] at covered
  exact covered

end ProjectReplay
end FormalEVM.IR.Auto.Batch
