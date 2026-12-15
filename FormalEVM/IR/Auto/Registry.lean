import FormalEVM.IR.Auto.ExternalLifetime

/-!
Pin a finite set of peer addresses once, after creation. The constructor
selects the addresses from calldata. The same condition then covers all
possible histories, with no assumption about the number, order, or
outcomes of foreign calls.
-/
namespace FormalEVM.DSL.Fixed
variable {σ : Type}

/-- All continuations use addresses from the selected fields. Every
successful transition preserves those fields, even after external calls. -/
structure FixedPeers (targets : σ → List Nat) (ds : List (Endpoint σ)) : Prop where
  uses : Dependencies (fun a req => req.target ∈ targets a) ds
  stable : ∀ initial, Invariant (fun z => targets z = targets initial) ds

macro "verify_peers " table:ident " with " fields:ident
    " [" calls:ident,* "]" " [" writes:ident,* "]" : tactic =>
  `(tactic| (
    constructor
    · verify_requests $table:ident with [$fields:ident, $[$calls:ident],*]
    · intro initial
      verify_preservation $table:ident with [$fields:ident, List.cons.injEq, $[$writes:ident],*]))


end FormalEVM.DSL.Fixed

namespace FormalEVM.IR.Auto
open EVM World.Execution DSL.Fixed FrameProof

variable {σ : Type} {c : Bytes} {ds : List (Endpoint σ)}
  {encode : σ → List Nat} {gs : List (Coverage.Group σ)}
  {ready : σ → Storage.State → Prop} {addr : World.Address}
  {a : σ} {j : State} {images : Remote.Images} {calls : List Invocation}
  {targets : σ → List Nat}

namespace FrameProof.Remote

/-- Each entry must be a real EVM address with a certificate against
the exact post-activation code map. No truncation of a DSL natural. -/
def RegistryOn (images : Images) (targets : List Nat) :=
  ∃ peers : List World.Address, peers.map Fin.val = targets ∧ Registry images peers

theorem RegistryOn.supported {caller : World.Address} {req : Request} {ns : List Nat}
    (installed : RegistryOn images ns) (mem : req.target ∈ ns) :
    Supported images caller req := by
  obtain ⟨peers,rfl,cert⟩ := installed
  obtain ⟨a,here,eq⟩ := List.mem_map.mp mem
  exact (cert a here).supported eq.symm

end FrameProof.Remote

namespace Coverage

/-- Add a source invariant to a coverage certificate without rechecking
its individual groups. -/
theorem Closed.withInvariant {inv : σ → Prop}
    (closed : Closed ready encode ds) (safe : Invariant inv ds) :
    Closed (fun a s => ready a s ∧ inv a) encode ds where
  fits h := closed.fits h.1
  openTxn h same := ⟨closed.openTxn h.1 same,h.2⟩
  post := by
    intro j f a t d mem h
    apply DSL.Fixed.Flow.All.combine (closed.post (f := f) (j := j) (t := t) mem h.1)
      (safe d mem a (Surface.message j f) (Surface.params d.header (World.Pure.input f)) h.2)
    exact fun _ post stable actual => ⟨post actual,stable⟩

theorem SupportedSeries.pinned (check : FixedPeers targets ds)
    (installed : Remote.RegistryOn images (targets a)) :
    SupportedSeries addr c (fun z s => ready z s ∧ targets z = targets a) ds gs images calls := by
  apply SupportedSeries.ofDependencies check.uses
  intro i mem j z online same req used
  exact installed.supported (online.2.2 ▸ used)

end Coverage

namespace Batch.Timed
open Coverage

/-- Each verifier supplies its condition on the actual installed bytes. The
receipt, invariant and history conclusions are independent of that choice. -/
def TotalWithChecks (registry : Remote.Images → List Nat → Prop)
    (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop) (targets : σ → List Nat) :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    (∀ a, invoke ctor r (decode plan.types.length data) = .done a →
      registry (fun b => if b = r.addr then rt else peers.code b) (targets a)) →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      final.ledger.code = (fun a => if a = r.addr then rt else peers.code a) ∧
      r.value = 0 ∧ data.length = 32*plan.types.length ∧ code = rt ∧
      ∃ a b, invoke ctor r (decode plan.types.length data) = .done a ∧
        Exact (encode a) s ∧ inv a ∧
        Explains (Online r.addr rt (fun z t => ready z t ∧ targets z = targets a))
          (StrictStep router ds groups encode) calls
          (Creation.activate r.addr code s peers op) a receipts final b ∧
        Online r.addr rt ready final b ∧ targets b = targets a ∧ DSL.Fixed.History ds a b ∧
        Exact (encode b) (project final r.addr) ∧ final.ledger.state.transient r.addr 0 = 0

abbrev TotalWithRegistry := @TotalWithChecks σ Remote.RegistryOn

theorem Certified.totalWithChecks {init rt : Bytes} {plan : Plan}
    {ctor : Constructor σ} {inv : σ → Prop} {router : Bucket.Plan} {events : List Event}
    {registry : Remote.Images → List Nat → Prop}
    (v : Certified init rt plan ctor encode inv router events ds gs ready)
    (check : FixedPeers targets ds)
    (supports : ∀ {addr z images calls}, registry images (targets z) →
      SupportedSeries addr rt (fun a s => ready a s ∧ targets a = targets z) ds gs images calls) :
    TotalWithChecks registry init rt plan ctor encode inv router ds gs ready targets := by
  intro r data code s fee peers op calls deployed native direct registry
  obtain ⟨empty,size,img,a,source,slots,valid,good⟩ := v.constructor.deployed deployed
  subst code
  obtain ⟨image,current⟩ := Creation.activated (addr := r.addr) (code := rt) (s := s)
    (peers := peers) (opening := op)
  have closed := v.closed.withInvariant (check.stable a)
  have world := supports (addr := r.addr) (calls := calls) (registry a source)
  obtain ⟨rs,final,b,ran,steps,post,same⟩ := v.runtime.totalHistory
    (fun g mem z t h => v.supplied g mem z t h.1) closed
    (j := Creation.activate r.addr rt s peers op) (a := a)
    ⟨image,v.closed.openTxn (v.establish good slots.fits valid) current,rfl⟩ native direct world
  have changes := projectStrict steps
  exact ⟨_,_,ran,same,empty,size,rfl,a,b,source,slots,good,steps,
    ⟨post.1,post.2.1⟩,post.2.2,sourceHistory changes,
    Exact.preserved v.width (current.trans slots) rfl direct changes⟩

theorem Certified.totalWithRegistry {init rt : Bytes} {plan : Plan}
    {ctor : Constructor σ} {inv : σ → Prop} {router : Bucket.Plan} {events : List Event}
    (v : Certified init rt plan ctor encode inv router events ds gs ready)
    (check : FixedPeers targets ds) :
    TotalWithRegistry init rt plan ctor encode inv router ds gs ready targets :=
  v.totalWithChecks check fun installed => SupportedSeries.pinned check installed

end Batch.Timed
end FormalEVM.IR.Auto
