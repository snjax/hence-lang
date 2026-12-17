import FormalEVM.IR.Auto.Batch.ProjectStart
import FormalEVM.IR.Auto.ServiceUnlocked

/-! One history across activation. Earlier approvals and later nested calls
    share a single per-address scope. The checker includes rolled-back calls
    when choosing keys, and applies each storage transition only on commit. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.Bootstrap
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
  admit tail := c.admit (fs ++ tail)
  valid h := ⟨c.valid h,openScope _⟩
  allowed h := c.allowed h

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

def Final (boot : Bytes) (plan : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool) (fs : List Frame) (item : Bundle.Item)
    (net : List Bundle.Item) (j : State) (xs : List ServiceReplay.Request) (qs : List RecordedCall) (k : State) :=
  let c := PairNetwork.checks boot plan ctor slots pairs safe p events ds gs r w guarded
  c.separate (fs ++ Checks.footprint item.target qs) = true →
    (combine c fs (covered fs)).Projected [item] net j xs qs k

theorem result (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (installed : Bundle.Installed net j)
    (linked : ∀ d ∈ net, ServiceNetwork d net j World.Execution.Coverage.Ordinary)
    (member : item ∈ net) (orig : Origin boot code item.target fs item.post.current)
    (image : item.image = code)
    (clear : guarded = false → Unlocked.check [item] j = true)
    (fit : Admits net (fun _ _ => True) World.Execution.Coverage.Ordinary j xs)
    {qs k} (ran : driveJournal j xs = some (qs,k)) :
    Final boot plan ctor slots pairs safe p events ds gs r w guarded fs item net j xs qs k := by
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
  apply projected
  intro d m
  cases List.mem_singleton.mp m
  exact both.valid sep

end FormalEVM.IR.Auto.Batch.ProjectReplay.Bootstrap
