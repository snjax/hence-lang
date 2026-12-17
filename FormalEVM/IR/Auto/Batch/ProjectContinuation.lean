import FormalEVM.IR.Auto.Batch.ProjectUpgrade

/-! Resume a linked project after a transaction-boundary code replacement.
    The new client has no constructor invocation. All roots start at the
    storage and balances left by the first journal. The second journal
    supplies its own keys, including entries through other contracts. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
open World World.Execution Proof ServiceReplay Timed DSL.Fixed
attribute [local irreducible] World.Execution.run Creation.run step driveJournal

variable {init rt code : Bytes} {peers : Images} {roles : List (Nat × Address)}
    {txs : List Transaction} {σ τ : Type} {p0 : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (IR.Auto.Coverage.Group σ)} {r w : List Nat} {migrate : σ → τ}
    {boot' : Bytes} {p0' : Timed.Plan} {ctor' : Constructor τ}
    {slots' : τ → List Nat} {pairs' : τ → Nat → Nat → Nat} {safe' : τ → Prop}
    {p' : Bucket.Plan} {events' : List Event} {ds' : List (Endpoint τ)}
    {gs' : List (IR.Auto.Coverage.Group τ)} {r' w' : List Nat}
    {j k : State} {net : List Bundle.Item} {item : Bundle.Item}
    {xs : List ServiceReplay.Request} {qs : List RecordedCall}

def snapshot (j : State) (d : Bundle.Item) := peer j ⟨d.target,j.ledger.code d.target,none⟩

/-- Each root's code and initial storage come from the updated ledger. -/
private theorem relink (native : ∀ d ∈ net, Calls.precompile d.target = false)
    (covered : ∀ x, Coverage.accepts (j.ledger.code x) = true) :
    let roots := net.map (snapshot j)
    Bundle.Installed roots j ∧ ∀ d ∈ roots, ServiceNetwork d roots j Coverage.Ordinary := by
  have installed : Bundle.Installed (net.map (snapshot j)) j := by
    intro d m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  refine ⟨installed,?_⟩
  intro d m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  refine ⟨m,installed,rfl,native v mv,covered v.target,?_⟩
  intro k f same _ valid l g node
  exact ⟨by rw [node.images,same]; exact covered _,valid node⟩

namespace Resume
open ServiceRoots

def path (slots : τ → List Nat) (pairs : τ → Nat → Nat → Nat) (safe : τ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint τ))
    (gs : List (IR.Auto.Coverage.Group τ)) (r w : List Nat) (live : LP.Scope) :=
  PairNetwork.Path (PairHistory.Ready live slots pairs safe)
    (fun q x y => PairHistory.ReceiptAt true p events slots pairs ds
      (PairHistory.groups gs r w) q.entry x q.frame q.receipt y)

def spec (slots : τ → List Nat) (pairs : τ → Nat → Nat → Nat) (safe : τ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint τ))
    (gs : List (IR.Auto.Coverage.Group τ)) (r w : List Nat) : Interface LP.Scope where
  valid := LP.Separate
  allowed live j f := PairNetwork.gate true j f ∧ PairHistory.Covers ds r w live f
  result live d calls last := ∀ a, PairHistory.Ready live slots pairs safe a d.post →
    ∃ b, path slots pairs safe p events ds gs r w live a calls b ∧
      PairHistory.Ready live slots pairs safe b last ∧ History ds a b

def checks (past : List PairScope.Key) :
    Checks (spec slots' pairs' safe' p' events' ds' gs' r' w') where
  scope fs := PairScope.scope (past ++ PairNetwork.keys ds' r' w' fs)
  separate fs := PairScope.check (fun key => LP.limit key.1 key.2)
    (past ++ PairNetwork.keys ds' r' w' fs)
  admit fs _ f := decide (f ∈ fs)
  valid h := PairScope.separate h
  allowed := by
    intro fs j f h
    exact ⟨fun off => by contradiction,PairScope.includes fun _ hk =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,of_decide_eq_true h,hk⟩)⟩

theorem rule
    (cert : PairCertificate boot' code p0' ctor' slots' pairs' safe' p' events' ds' gs' r' w')
    (image : item.image = code) :
    (spec slots' pairs' safe' p' events' ds' gs' r' w').Rule item := by
  intro live sep calls last record a ready
  rw [image] at record
  exact PairNetwork.audit cert (by intro h; contradiction) sep record ready .nil

def Follows (slots : τ → List Nat) (pairs : τ → Nat → Nat → Nat) (safe : τ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint τ))
    (gs : List (IR.Auto.Coverage.Group τ)) (r w : List Nat) (live : LP.Scope)
    (owner : Address) (start : State) (rs : List RecordedCall) (final : State) :=
  ∃ calls, Projection.Extracts owner rs calls ∧
    ∀ a, PairHistory.Ready live slots pairs safe a (project start owner) →
      ∃ b, path slots pairs safe p events ds gs r w live a calls b ∧
        PairHistory.Ready live slots pairs safe b (project final owner) ∧ History ds a b

/-- Both DSL paths meet at exactly the same source state. In particular
    the post-switch audit cannot choose a different representable state. -/
def Chain (init : Bytes) (p0 : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (IR.Auto.Coverage.Group σ)) (r w : List Nat) (migrate : σ → τ)
    (slots' : τ → List Nat) (pairs' : τ → Nat → Nat → Nat) (safe' : τ → Prop)
    (p' : Bucket.Plan) (events' : List Event) (ds' : List (Endpoint τ))
    (gs' : List (IR.Auto.Coverage.Group τ)) (r' w' : List Nat)
    (live : LP.Scope) (item : Bundle.Item) (qs rs : List RecordedCall) (k final : State) :=
  ∀ (req : Creation.Request) (data : Bytes), req.addr = item.target → item.init = init ++ data →
    Creation.run item.init req = .created item.image item.post item.paid →
    ∃ before after a b c, Projection.Extracts item.target qs before ∧
      Projection.Extracts item.target rs after ∧
      invoke ctor req (decode p0.types.length data) = .done a ∧
      path slots pairs safe p events ds gs r w live a before b ∧ History ds a b ∧
      PairHistory.Ready live slots pairs safe b (project k item.target) ∧
      slots' (migrate b) = slots b ∧ pairs' (migrate b) = pairs b ∧
      PairHistory.Ready live slots' pairs' safe' (migrate b) (project k item.target) ∧
      path slots' pairs' safe' p' events' ds' gs' r' w' live (migrate b) after c ∧
      History ds' (migrate b) c ∧
      PairHistory.Ready live slots' pairs' safe' c (project final item.target)

theorem chain {op : Opening} {rs final} {extra : List PairScope.Key}
    (boundary : migrationAt init p0 ctor slots pairs safe p events ds gs r w migrate
      slots' pairs' safe' extra j item net xs qs k)
    (next : Follows slots' pairs' safe' p' events' ds' gs' r' w'
      (PairScope.scope (prefixKeys ds r w item qs ++ extra)) item.target
        (PairHistory.replaceImage item.target code k op) rs final) :
    Chain init p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe'
      p' events' ds' gs' r' w' (PairScope.scope (prefixKeys ds r w item qs ++ extra)) item qs rs k final := by
  intro req data own eq made
  obtain ⟨before,a,b,ex,source,path,past,ready,left,right,switched,_⟩ := boundary.2 req data own eq made
  obtain ⟨after,ex',applyNext⟩ := next
  obtain ⟨c,path',post,future⟩ := applyNext (migrate b) (switched.same rfl)
  exact ⟨before,after,a,b,c,ex,ex',source,path,past,ready,left,right,switched,path',future,post⟩

end Resume

def continuation (init rt : Bytes) (p0 : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (IR.Auto.Coverage.Group σ)) (r w : List Nat)
    (migrate : σ → τ) (code : Bytes)
    (slots' : τ → List Nat) (pairs' : τ → Nat → Nat → Nat) (safe' : τ → Prop)
    (p' : Bucket.Plan) (events' : List Event) (ds' : List (Endpoint τ))
    (gs' : List (IR.Auto.Coverage.Group τ)) (r' w' : List Nat) : Audit :=
  combine (upgrade init rt p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe')
    (fun j item net xs qs k => ∀ op : Opening,
      let start := PairHistory.replaceImage item.target code k op
      let roots := net.map (snapshot start)
      start.ledger.state.current = k.ledger.state.current ∧ start.ledger.nonce = k.ledger.nonce ∧
      start.ledger.balance = k.ledger.balance ∧ start.ledger.code item.target = code ∧
      (∀ x, x ≠ item.target → start.ledger.code x = k.ledger.code x) ∧
      ∀ ys, ServiceRoots.admission roots start ys = true →
        ∃ rs final, driveJournal start ys = some (rs,final) ∧
          rs.map (fun q => (q.frame,q.keep)) = ys.map (fun i => (i.frame,i.keep)) ∧
          final.ledger.code = start.ledger.code ∧ ServiceNetwork.Observed roots rs final ∧
          (∀ q ∈ rs, q.frame.codeAt = q.frame.owner ∧ Coverage.Network q.entry q.frame) ∧
          let extra := prefixKeys ds' r' w' item rs
          let live := PairScope.scope (prefixKeys ds r w item qs ++ extra)
          upgradeKeys ds r w extra item qs = true →
            migrationAt init p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe'
              extra j item net xs qs k ∧
            Resume.Follows slots' pairs' safe' p' events' ds' gs' r' w'
              live item.target start rs final ∧
            Resume.Chain init p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe'
              p' events' ds' gs' r' w' live item qs rs k final)

theorem resume
    (prior : upgrade init rt p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe'
      j item net xs qs k)
    (member : item ∈ net) (native : ∀ d ∈ net, Calls.precompile d.target = false)
    (covered : ∀ x, Coverage.accepts (k.ledger.code x) = true)
    (cert : PairCertificate boot' code p0' ctor' slots' pairs' safe' p' events' ds' gs' r' w')
    (accepted : Coverage.accepts code = true) :
    continuation init rt p0 ctor slots pairs safe p events ds gs r w migrate code
      slots' pairs' safe' p' events' ds' gs' r' w' j item net xs qs k := by
  refine ⟨prior,?_⟩
  intro op start roots
  have own : start.ledger.code item.target = code := by simp [start,PairHistory.replaceImage,Opening.enter]
  have away (x : Address) (h : x ≠ item.target) : start.ledger.code x = k.ledger.code x := by
    simp [start,PairHistory.replaceImage,Opening.enter,h]
  have all (x) : Coverage.accepts (start.ledger.code x) = true := by
    by_cases eq : x = item.target
    · rw [eq,own]; exact accepted
    rw [away _ eq]; exact covered _
  obtain ⟨installed,linked⟩ := relink native all
  refine ⟨rfl,rfl,rfl,own,away,?_⟩
  intro ys admit
  let d := snapshot start item
  have subset : [d] ⊆ roots := by
    intro z mem
    cases List.mem_singleton.mp mem
    exact List.mem_map_of_mem member
  let c : ServiceRoots.Checks (Resume.spec slots' pairs' safe' p' events' ds' gs' r' w') :=
    Resume.checks (prefixKeys ds r w item qs)
  let policy : c.DomainRule := ⟨fun _ _ => True,fun mem _ => c.allowed (decide_eq_true mem)⟩
  have inputs := ((ServiceRoots.decideAdmission installed linked ys).mp admit).mapDomain
    (after := c.ReachableDomain policy [d]) (fun _ _ _ _ _ _ _ => trivial)
  have rules := Resume.rule cert (item := d) own
  obtain ⟨rs,final,ran,order,images,seen,ordinary,projected⟩ :=
    c.universal policy installed linked subset (by simpa using rules) inputs
  refine ⟨rs,final,ran,order,images,seen,ordinary,?_⟩
  intro extra live pass
  have boundary := prior.2 extra pass
  have separated : c.Separated [d] rs := by
    intro z mem
    cases List.mem_singleton.mp mem
    exact boundary.1
  obtain ⟨calls,last,ex,_,path,slotsEq⟩ := (projected separated).2.2 d (.head _)
  have next : Resume.Follows slots' pairs' safe' p' events' ds' gs' r' w'
      live item.target start rs final := by
    refine ⟨calls,ex,?_⟩
    intro a ready
    obtain ⟨b,h,post,history⟩ := path a ready
    exact ⟨b,h,post.same slotsEq,history⟩
  exact ⟨boundary,next,Resume.chain (op := op) (code := code) boundary next⟩

theorem Certified.continueWith
    (prior : Certified init rt peers roles txs
      (ProjectNetwork.upgrade init rt p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe'))
    (cert : PairCertificate boot' code p0' ctor' slots' pairs' safe' p' events' ds' gs' r' w')
    (accepted : Coverage.accepts code = true) :
    Certified init rt peers roles txs
      (continuation init rt p0 ctor slots pairs safe p events ds gs r w migrate code
        slots' pairs' safe' p' events' ds' gs' r' w') := by
  obtain ⟨d,s,fee,found,made,ready,any⟩ := prior
  refine ⟨d,s,fee,found,made,ready,?_⟩
  intro xs admit
  obtain ⟨qs,k,ran,order,images,seen,all,audit⟩ := any xs admit
  refine ⟨qs,k,ran,order,images,seen,all,resume audit (.head _) (fun v m => (ready.linked v m).native)
    ?_ cert accepted⟩
  rw [images]
  exact ready.covered

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
