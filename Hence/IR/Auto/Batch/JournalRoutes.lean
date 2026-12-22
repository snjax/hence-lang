import Hence.IR.Auto.Batch.JournalPolicy
import Hence.IR.Auto.Batch.JournalLedger

/-! Reconstruct the client's role bindings before each call in a mixed network.
    Direct calls to the provider can have descendants. Only the remaining
    peers have to be local. No prefix states or issuer addresses are supplied. -/
namespace Hence.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof ProjectReplay FrameProof
attribute [local irreducible] World.Execution.run Creation.run

def localPeers (roots : List Root) (token : Address) :=
  roots.all fun r => r.addr == token || World.Execution.Coverage.localOnly r.code

def ForeignChecks (dep : Option Deployment) (token : Address) (check : Remote.Images → Frame → Frame → Prop) :=
  ∀ a, dep = some a → ∀ xs qs k, direct a xs = true →
    ServiceRoots.Admits a.network (fun _ _ => True) Coverage.Ordinary a.entry xs →
    driveJournal a.entry xs = some (qs,k) →
    ∀ q ∈ qs, q.frame.owner ≠ token → ∀ x ∈ q.receipt.observed, check a.entry.ledger.code q.frame x.frame

def ForeignEntries (dep : Option Deployment) (token : Address) (hs : List DSL.Fixed.Header) :=
  ForeignChecks dep token (fun _ _ => checkedFrame token hs)

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {peers : Images} {txs : List Transaction}
    {roots : List Root} {token : Address} {events : List DSL.Fixed.Event} {codes : List Bytes}
    {accounted : Accounting} {hs : List DSL.Fixed.Header}

/-- After any executed direct prefix there is just one kind of request
    that may need an unsupported child. The conclusion covers all other
    roots even after a nonlocal, possibly discarded, provider call. -/
def ExceptTotal (dep : Option Deployment) (token : Address) (accepts : ExceptionSet) :=
  ∀ a, dep = some a → ∀ xs qs k, direct a xs = true → driveJournal a.entry xs = some (qs,k) →
    ∀ i : Request, direct a [i] = true → World.Execution.run (i.credit k) i.frame = none →
      i.frame.owner = token ∧ accepts (World.Pure.input i.frame)

private def NextRoot (dep : Option Deployment) (token : Address) (check : Remote.Images → Frame → Frame → Prop)
    (accepts : ExceptionSet) :=
  ∀ a, dep = some a → ∀ xs qs k, ServiceRoots.Admits a.network (fun _ _ => True)
    Coverage.Ordinary a.entry xs → driveJournal a.entry xs = some (qs,k) →
    ∀ i : Request, direct a [i] = true → ¬ (i.frame.owner = token ∧ accepts (World.Pure.input i.frame)) →
      ∃ o, World.Execution.run (i.credit k) i.frame = some o ∧
        ∀ x ∈ o.observed, check a.entry.ledger.code i.frame x.frame

private theorem nextRoot {Scope : Type} {accepts : ExceptionSet} {c : Leaf.Catalog Scope}
    (cert : Timed.Certified init rt plan ctor encode inv router events ds groups pre)
    (fixed : DSL.Fixed.FixedPeers targets ds)
    {check : Remote.Images → Frame → Frame → Prop}
    (bound : ∀ ⦃j a f o b⦄, IR.Auto.Coverage.StrictStep router ds groups encode j a f o b →
      Remote.pins j.ledger.code (targets a) codes = true → j.ledger.code token = c.profile.code →
      ∀ x ∈ o.observed, check j.ledger.code f x.frame)
    (active : FromActivation init rt plan ctor encode inv router ds groups pre targets codes accounted peers txs)
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (present : installed init rt peers txs token c = true)
    (others : localPeers roots token = true)
    (cover : Timed.NetworkRoles rt pre targets codes)
    (exposed : access init rt peers txs roots = true)
    (ordinary : ∀ f : Frame, f.owner = token → f.codeAt = f.owner → ¬ accepts (Pure.input f) →
      ∃ r ∈ roots, r.permits f) :
    NextRoot (deploy ((init,rt)::peers) txs roots) token check accepts := by
  obtain ⟨d,s,fee,z,found,native,created,invoked,initial,valid,base⟩ := active
  obtain ⟨d',s',fee',same,made,all⟩ := network
  cases Option.some.inj (found.symm.trans same)
  rw [created] at made
  cases made
  simp only [installed,found,Option.any_some,decide_eq_true_eq] at present
  rw [access,found] at exposed
  intro a deployed past qs mid admit ran i request outside
  obtain ⟨direct,atSite⟩ := direct.iff.mp request i (.head _)
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  let entry := Creation.activate d.request.addr rt s d.peers {}
  obtain ⟨_,_,prefixRan,_,images,_,checkedHistory⟩ := (all {}).2 past admit
  cases Option.some.inj (ran.symm.trans prefixRan)
  have sameCode : (i.credit mid).ledger.code = entry.ledger.code := (i.images _).trans images
  have selected : publicRoles roots (i.credit mid).ledger.code = true := by
    rw [sameCode]
    exact exposed
  by_cases clientCall : i.frame.owner = d.request.addr
  · obtain ⟨_,_,_,record,_,slots⟩ := checkedHistory.history _ (.head _)
    obtain ⟨_,_,_,a,iv,_,wf,_⟩ := cert.constructor.deployed created
    rw [invoked] at iv
    cases iv
    obtain ⟨b,path,ready,_⟩ := Timed.FixedNetwork.audit cert record (cert.establish valid initial.fits wf) initial
    have online : IR.Auto.Coverage.Online d.request.addr rt pre (i.credit mid) b :=
      ⟨(congrFun sameCode _).trans Creation.activated.1,
        cert.closed.openTxn ready ((congrFun (i.slots _) _).trans slots)⟩
    obtain ⟨_,_,_,run,pins,_⟩ := base {} [] (by simp)
    cases Option.some.inj run
    have pinned : Remote.pins (i.credit mid).ledger.code (targets b) codes = true := by
      rw [sameCode,(fixed.stable z).history rfl (path.history .nil)]
      exact pins
    have own : IR.Auto.Coverage.Direct d.request.addr i.frame := ⟨direct.trans clientCall,clientCall⟩
    obtain ⟨o,actual⟩ := Coverage.network_total (cover online native own pinned)
    obtain ⟨_,step,_⟩ := cert.runtime.strictNext cert.supplied cert.closed online own actual
    refine ⟨o,actual,?_⟩
    change ∀ x ∈ o.observed, check entry.ledger.code i.frame x.frame
    rw [← sameCode]
    exact bound step pinned ((congrFun sameCode token).trans
      ((Creation.others present.1).1.trans present.2.2))
  · by_cases owner : i.frame.owner = token
    · obtain ⟨o,actual,empty⟩ := receiptOfPermitted (j := i.credit mid) selected
        (ordinary i.frame owner direct (fun accepted => outside ⟨owner,accepted⟩))
      exact ⟨o,actual,by simp [empty]⟩
    simp only [Bundle.sites,List.map_cons,List.map_map,List.mem_cons,List.mem_map,
      client,peer,Function.comp_apply] at atSite
    obtain ⟨role,row,hit⟩ := atSite.resolve_left clientCall
    have quiet := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp others role row)).resolve_left
      (fun e => owner (hit.symm.trans (eq_of_beq e)))
    have passed := List.all_eq_true.mp selected role row
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at passed
    have addr := direct.trans hit.symm
    have loaded : (i.credit mid).ledger.code i.frame.codeAt = role.code := addr.symm ▸ passed.1.2
    obtain ⟨o,actual⟩ := Coverage.local_total (f := i.frame) quiet loaded (addr.symm ▸ passed.1.1)
    exact ⟨o,actual,by simp [Coverage.local_quiet quiet loaded actual]⟩

theorem foreignChecks {Scope : Type} {accepts : ExceptionSet} {c : Leaf.Catalog Scope}
    (cert : Timed.Certified init rt plan ctor encode inv router events ds groups pre)
    (fixed : DSL.Fixed.FixedPeers targets ds)
    {check : Remote.Images → Frame → Frame → Prop}
    (bound : ∀ ⦃j a f o b⦄, IR.Auto.Coverage.StrictStep router ds groups encode j a f o b →
      Remote.pins j.ledger.code (targets a) codes = true → j.ledger.code token = c.profile.code →
      ∀ x ∈ o.observed, check j.ledger.code f x.frame)
    (active : FromActivation init rt plan ctor encode inv router ds groups pre targets codes accounted peers txs)
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (present : installed init rt peers txs token c = true)
    (others : localPeers roots token = true)
    (cover : Timed.NetworkRoles rt pre targets codes)
    (exposed : access init rt peers txs roots = true)
    (ordinary : ∀ f : Frame, f.owner = token → f.codeAt = f.owner → ¬ accepts (Pure.input f) →
      ∃ r ∈ roots, r.permits f) :
    ForeignChecks (deploy ((init,rt)::peers) txs roots) token check ∧
    ExceptTotal (deploy ((init,rt)::peers) txs roots) token accepts := by
  have nextCall := nextRoot (c := c) cert fixed bound active network present others cover exposed ordinary
  constructor
  · intro a deployed xs qs k inputs fit played q mem other
    obtain ⟨past,i,later,prior,mid,o,joined,admit,ran,_,_,_,actual,rfl⟩ := callPrefix fit played mem
    have request : direct a [i] = true := direct.iff.mpr (by
      intro j m
      cases List.mem_singleton.mp m
      exact direct.iff.mp inputs i (joined.symm ▸ List.mem_append_right past (.head later)))
    obtain ⟨u,done,all⟩ := nextCall a deployed past prior mid admit ran i request (fun h => other h.1)
    cases Option.some.inj (actual.symm.trans done)
    exact all
  · intro a deployed xs qs k inputs played i request stuck
    apply Classical.byContradiction
    intro outside
    obtain ⟨o,actual,_⟩ := nextCall a deployed xs qs k
      (ServiceRoots.Admits.of_run played (direct.iff.mp inputs))
      played i request outside
    rw [stuck] at actual
    contradiction

theorem foreignEntries {Scope : Type} {accepts : ExceptionSet} {c : Leaf.Catalog Scope}
    (cert : Timed.Certified init rt plan ctor encode inv router events ds groups pre)
    (fixed : DSL.Fixed.FixedPeers targets ds)
    (bound : Timed.BoundRoles router ds groups encode targets codes (localABI c.profile.code hs))
    (active : FromActivation init rt plan ctor encode inv router ds groups pre targets codes accounted peers txs)
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (present : installed init rt peers txs token c = true)
    (others : localPeers roots token = true)
    (cover : Timed.NetworkRoles rt pre targets codes)
    (exposed : access init rt peers txs roots = true)
    (ordinary : ∀ f : Frame, f.owner = token → f.codeAt = f.owner → ¬ accepts (Pure.input f) →
      ∃ r ∈ roots, r.permits f) :
    ForeignEntries (deploy ((init,rt)::peers) txs roots) token hs ∧
    ExceptTotal (deploy ((init,rt)::peers) txs roots) token accepts := by
  exact foreignChecks (check := fun _ _ => checkedFrame token hs) cert fixed
    (fun _ _ _ _ _ step pinned loaded => delivered (bound step pinned) loaded (by simp))
    active network present others cover exposed ordinary

end Hence.IR.Auto.Batch.JournalReplay
