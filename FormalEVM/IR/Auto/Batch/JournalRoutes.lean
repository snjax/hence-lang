import FormalEVM.IR.Auto.Batch.JournalPolicy
import FormalEVM.IR.Auto.Batch.JournalLedger

/-! Reconstruct the client's role bindings before each call in a mixed network.
    Direct calls to the provider can have descendants. Only the remaining
    peers have to be local. No prefix states or issuer addresses are supplied. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof ProjectReplay FrameProof
attribute [local irreducible] World.Execution.run Creation.run

def localPeers (roots : List Root) (token : Address) :=
  roots.all fun r => r.addr == token || World.Execution.Coverage.localOnly r.code

def ForeignEntries (dep : Option Deployment) (token : Address) (hs : List DSL.Fixed.Header) :=
  ∀ a, dep = some a → ∀ xs qs k, direct a xs = true →
    ServiceRoots.Admits a.network (fun _ _ => True) Coverage.Ordinary a.entry xs →
    driveJournal a.entry xs = some (qs,k) →
    ∀ q ∈ qs, q.frame.owner ≠ token → ∀ x ∈ q.receipt.observed, checkedFrame token hs x.frame

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {peers : Images} {txs : List Transaction}
    {roots : List Root} {token : Address} {events : List DSL.Fixed.Event} {codes : List Bytes}
    {accounted : Accounting} {hs : List DSL.Fixed.Header}

theorem foreignEntries {Scope : Type} {c : Leaf.Catalog Scope}
    (cert : Timed.Certified init rt plan ctor encode inv router events ds groups pre)
    (fixed : DSL.Fixed.FixedPeers targets ds)
    (bound : Timed.BoundRoles router ds groups encode targets codes (localABI c.profile.code hs))
    (active : FromActivation init rt plan ctor encode inv router ds groups pre targets codes accounted peers txs)
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (present : installed init rt peers txs token c = true)
    (others : localPeers roots token = true) :
    ForeignEntries (deploy ((init,rt)::peers) txs roots) token hs := by
  obtain ⟨d,s,fee,z,found,_,created,invoked,initial,valid,base⟩ := active
  obtain ⟨d',s',fee',same,made,all⟩ := network
  cases Option.some.inj (found.symm.trans same)
  rw [created] at made
  cases made
  simp only [installed,found,Option.any_some,decide_eq_true_eq] at present
  intro a deployed xs qs k inputs fit played q mem other
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  let entry := Creation.activate d.request.addr rt s d.peers {}
  obtain ⟨past,i,later,prior,mid,o,joined,admit,ran,_,direct,_,actual,rfl⟩ := callPrefix fit played mem
  obtain ⟨_,_,prefixRan,_,images,_,_,_,result⟩ := (all {}).2 past admit
  cases Option.some.inj (ran.symm.trans prefixRan)
  have sameCode : (i.credit mid).ledger.code = entry.ledger.code := (i.images _).trans images
  change i.frame.owner ≠ token at other
  by_cases clientCall : i.frame.owner = d.request.addr
  · obtain ⟨_,_,_,record,_,slots⟩ := result _ (.head _)
    obtain ⟨_,_,_,a,iv,_,wf,_⟩ := cert.constructor.deployed created
    rw [invoked] at iv
    cases iv
    obtain ⟨b,path,ready,_⟩ := Timed.FixedNetwork.audit cert record (cert.establish valid initial.fits wf) initial
    have online : IR.Auto.Coverage.Online d.request.addr rt pre (i.credit mid) b :=
      ⟨(congrFun sameCode _).trans Creation.activated.1,
        cert.closed.openTxn ready ((congrFun (i.slots _) _).trans slots)⟩
    obtain ⟨_,step,_⟩ := cert.runtime.strictNext cert.supplied cert.closed online
      ⟨direct.trans clientCall,clientCall⟩ actual
    obtain ⟨_,_,_,run,pins,_⟩ := base {} [] (by simp)
    cases Option.some.inj run
    have pinned : Remote.pins (i.credit mid).ledger.code (targets b) codes = true := by
      rw [sameCode,(fixed.stable z).history rfl (path.history .nil)]
      exact pins
    exact delivered (bound step pinned) ((congrFun sameCode token).trans
      ((Creation.others present.1).1.trans present.2.2)) (by simp)
  · have atSite := (JournalReplay.direct.iff.mp inputs i (joined.symm ▸ List.mem_append_right past (.head later))).2.2
    simp only [Bundle.sites,List.map_cons,List.map_map,List.mem_cons,List.mem_map,
      client,peer,Function.comp_apply] at atSite
    obtain ⟨role,row,hit⟩ := atSite.resolve_left clientCall
    have quiet := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp others role row)).resolve_left
      (fun e => other (hit.symm.trans (eq_of_beq e)))
    have loaded : entry.ledger.code role.addr = role.code :=
      (all {}).1 _ (.tail _ (List.mem_map.mpr ⟨role,row,rfl⟩))
    rw [hit,← direct,← sameCode] at loaded
    intro x inside
    change x ∈ o.observed at inside
    rw [Coverage.local_quiet quiet loaded actual] at inside
    contradiction

end FormalEVM.IR.Auto.Batch.JournalReplay
