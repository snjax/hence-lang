import Hence.IR.Auto.Batch.ProjectStart
import Hence.IR.Auto.Batch.PairVisits
import Hence.IR.Auto.ServiceUnlocked

/-! One history across activation. Earlier approvals and later nested calls
    share a single per-address scope. The checker includes rolled-back calls
    when choosing keys, and applies each storage transition only on commit. -/
namespace Hence.IR.Auto.Batch.ProjectReplay.Bootstrap
open World World.Execution Proof ServiceReplay ServiceRoots

variable {spec : Interface LP.Scope} {boot code : Bytes} {fs : List Frame}
    {st mid last : EVM.Storage.State} {beforeCalls calls : List RecordedCall}
    {x : Address} {allowed : Domain} {item : Bundle.Item}

private theorem append (a : Recorded code x allowed st beforeCalls mid)
    (same : last.current = mid.current) {out}
    (b : Recorded code x allowed last calls out) :
    ∃ z, Recorded code x allowed st (beforeCalls ++ calls) z ∧ out.current = z.current := by
  induction a with
  | nil =>
    cases b with
    | nil => exact ⟨_,.nil,same⟩
    | cons own img ok eq ran more =>
      exact ⟨_,.cons own img ok (eq.trans same) ran more,rfl⟩
  | cons own img ok eq ran _ ih =>
    obtain ⟨z,rest,final⟩ := ih same
    exact ⟨z,.cons own img ok eq ran rest,final⟩

def resumed (spec : Interface LP.Scope) (fs : List Frame) : Interface LP.Scope where
  valid live := spec.valid live ∧ Open fs (spec.allowed live)
  allowed := spec.allowed
  result live item calls last :=
    ∃ src : Bundle.Item, ∃ head : List RecordedCall, ∃ final : EVM.Storage.State, src.target = item.target ∧ src.image = item.image ∧
      head.map RecordedCall.frame = fs ∧ last.current = final.current ∧
      spec.result live src (head ++ calls) final

theorem liftRule (orig : Origin boot code item.target fs item.post.current)
    (image : item.image = code)
    (useRule : ∀ src, Timed.FixedNetwork.Origin boot code src → spec.Rule src) :
    (resumed spec fs).Rule item := by
  obtain ⟨src,addr,made,head,mid,frames,slots,replay⟩ := orig
  obtain ⟨_,_,_,_,_,im⟩ := id made
  intro live ok calls last record
  have prior := replay _ ok.2
  rw [image] at record
  obtain ⟨z,both,final⟩ := append prior slots record
  refine ⟨src,head,z,addr,im.trans image.symm,frames,final,useRule src made live ok.1 _ _ ?_⟩
  rw [im,addr]
  exact both

def combine (c : Checks spec) (fs : List Frame)
    (openScope : ∀ tail, Open fs (spec.allowed (c.scope (fs ++ tail)))) :
    Checks (resumed spec fs) where
  scope tail := c.scope (fs ++ tail)
  separate tail := c.separate (fs ++ tail)
  admit := c.admit
  valid h := ⟨c.valid h,openScope _⟩
  allowed mem := c.allowed (List.mem_append_right _ mem)

def extend (c : Checks spec) (fs : List Frame)
    (openScope : ∀ tail, Open fs (spec.allowed (c.scope (fs ++ tail)))) (rule : c.DomainRule) :
    (combine c fs openScope).DomainRule where
  ambient := rule.ambient
  covers mem h := rule.covers (List.mem_append_right _ mem) h


open DSL.Fixed
variable {σ : Type} {guarded : Bool}
    {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (IR.Auto.Coverage.Group σ)} {r w : List Nat} {net : List Bundle.Item}
    {j : State} {xs : List ServiceReplay.Request}

theorem covered (fs tail : List Frame) :
    Open fs ((PairNetwork.spec boot plan ctor slots pairs safe p events ds gs r w guarded).allowed
      ((PairNetwork.checks boot plan ctor slots pairs safe p events ds gs r w guarded).scope (fs ++ tail))) :=
  fun _ m _ free => ⟨fun _ => free,PairNetwork.includes (List.mem_append_left _ m)⟩

/-- The committed projection and every tentative state transition use one
    footprint and the same checked journal. Leaf certificates, admission and
    the initial model are conclusions, never assumptions on the caller. -/
def Audited (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool) (fs : List Frame) (item : Bundle.Item)
    (net : List Bundle.Item) (j : State) (xs : List ServiceReplay.Request) (qs : List RecordedCall) (k : State) :=
  let c := PairNetwork.checks boot plan ctor slots pairs safe p events ds gs r w guarded
  let live := c.scope (fs ++ Checks.footprint item.target qs)
  (combine c fs (covered fs)).Projected [item] net j xs qs k ∧
    ∃ (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
      (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
      (quiet : World.Execution.Coverage.localOnly code = true) (sep : LP.Separate live),
    let l := PairNetwork.leaf item.target cert policy quiet sep
    ∃ req : Creation.Request, ∃ data st fee, ∃ head : List RecordedCall, ∃ a b,
      req.addr = item.target ∧ Creation.run (boot ++ data) req = .created code st fee ∧
      Timed.invoke ctor req (decode plan.types.length data) = .done a ∧
      Timed.Exact (slots a) st ∧ safe a ∧ pairs a = (fun _ _ => 0) ∧
      head.map RecordedCall.frame = fs ∧
      PairNetwork.Path (PairHistory.Ready live slots pairs safe)
        (fun q x y => PairHistory.ReceiptAt guarded p events slots pairs ds
          (PairHistory.groups gs r w) q.entry x q.frame q.receipt y) a head b ∧
      History ds a b ∧ l.ready j b ∧ ServiceReplay.Linked l b qs k

def Final (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool) (fs : List Frame) (item : Bundle.Item)
    (net : List Bundle.Item) (j : State) (xs : List ServiceReplay.Request) (qs : List RecordedCall) (k : State) :=
  let c := PairNetwork.checks boot plan ctor slots pairs safe p events ds gs r w guarded
  c.separate (fs ++ Checks.footprint item.target qs) = true →
    Audited boot code plan ctor slots pairs safe p events ds gs r w guarded fs item net j xs qs k

theorem result (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (installed : Bundle.Installed net j)
    (linked : ∀ d ∈ net, ServiceNetwork d net j World.Execution.Coverage.Ordinary)
    (member : item ∈ net) (orig : Origin boot code item.target fs item.post.current)
    (image : item.image = code)
    (clear : guarded = false → Unlocked.check [item] j = true)
    (fit : Admits net (fun _ _ => True) World.Execution.Coverage.Ordinary j xs)
    {qs k} (ran : driveJournal j xs = some (qs,k)) :
    Final boot code plan ctor slots pairs safe p events ds gs r w guarded fs item net j xs qs k := by
  let c := PairNetwork.checks boot plan ctor slots pairs safe p events ds gs r w guarded
  let both := combine c fs (covered fs)
  let domain := extend c fs (covered fs) PairNetwork.policy
  have subset : [item] ⊆ net := by simpa using member
  have permitted := Unlocked.inputs installed subset clear fit
  have inputs := permitted.mapDomain (after := both.ReachableDomain domain [item])
    (fun _ _ h _ _ node own off => h off node own)
  have rule := liftRule orig image (fun _ h => PairNetwork.rule cert policy h)
  obtain ⟨rs,last,played,_,_,_,_,projected⟩ :=
    both.universal domain installed linked subset (by simpa using rule) inputs
  cases Option.some.inj (played.symm.trans ran)
  intro sep
  have prior := projected (by
    intro d m
    cases List.mem_singleton.mp m
    exact both.valid sep)
  let live := c.scope (fs ++ Checks.footprint item.target qs)
  have separate : LP.Separate live := c.valid sep
  obtain ⟨src,head,stored,addr,img,framesEq,endEq,req,data,a,b,reqAddr,initEq,made,
      source,exactSlots,good,zero,past,bReady,history,_⟩ :=
    rule live ⟨separate,covered fs _⟩ [] item.post .nil
  rw [initEq,img,image] at made
  rw [List.append_nil] at past
  let l := PairNetwork.leaf item.target cert policy quiet separate
  have initial : l.ready j b := ⟨(installed item member).trans image,
    bReady.same ((linked item member).start.trans endEq)⟩
  refine ⟨prior,cert,policy,quiet,separate,req,data,src.post,src.paid,head,a,b,
    reqAddr.trans addr,made,source,exactSlots,good,zero,framesEq,past,history,initial,
    ServiceReplay.linkAt l initial ran ?_ ?_ ?_ ?_⟩
  · intro q m own
    have valid := prior.admitted.direct item (.head _) q m own
    exact ⟨valid.1.trans own,valid.2.2⟩
  · intro q m o h own
    exact PairNetwork.includes (List.mem_append_right fs
      (List.mem_flatMap.mpr ⟨q,m,List.mem_filter.mpr
        ⟨.tail _ (List.mem_map.mpr ⟨o,h,rfl⟩),beq_iff_eq.mpr own⟩⟩))
  · intro q m own
    exact (prior.admitted.direct item (.head _) q m own).2.1
  · intro q m away u f own visit
    exact (prior.admitted.nested item (.head _) q m away own visit).1

end Hence.IR.Auto.Batch.ProjectReplay.Bootstrap
