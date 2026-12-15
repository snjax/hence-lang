import FormalEVM.IR.Auto.WorldTotal

/-! Fresh activation with explicitly supported foreign bytecode.
The registry is checked against the code map *after* installation so that
an address alias cannot stand in for an independently certified peer. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution Coverage DSL.Fixed

def TotalWithPeers {σ : Type} (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop) :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    SupportedSeries r.addr rt ready ds groups
      (fun a => if a = r.addr then rt else peers.code a) calls →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      final.ledger.code = (fun a => if a = r.addr then rt else peers.code a) ∧
      r.value = 0 ∧ data.length = 32*plan.types.length ∧ code = rt ∧
      ∃ a b, invoke ctor r (decode plan.types.length data) = .done a ∧
        Exact (encode a) s ∧ inv a ∧
        Explains (Online r.addr rt ready) (StrictStep router ds groups encode) calls
          (Creation.activate r.addr code s peers op) a receipts final b ∧
        Online r.addr rt ready final b ∧ DSL.Fixed.History ds a b ∧
        Exact (encode b) (project final r.addr) ∧ final.ledger.state.transient r.addr 0 = 0

theorem Certified.totalWithPeers {σ : Type} {init rt : Bytes} {plan : Plan}
    {ctor : Constructor σ} {encode : σ → List Nat} {inv : σ → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {ready : σ → Storage.State → Prop}
    (v : Certified init rt plan ctor encode inv router events ds groups ready) :
    TotalWithPeers init rt plan ctor encode inv router ds groups ready := by
  intro r data code s fee peers op calls deployed native direct world
  obtain ⟨_,_,img,a,_,slots,valid,good⟩ := v.constructor.deployed deployed
  subst code
  obtain ⟨image,current⟩ := Creation.activated (addr := r.addr) (code := rt) (s := s)
    (peers := peers) (opening := op)
  have online : Online r.addr rt ready (Creation.activate r.addr rt s peers op) a :=
    ⟨image,v.closed.openTxn (v.establish good slots.fits valid) current⟩
  obtain ⟨_,_,_,ran,_,_,same⟩ := v.runtime.totalHistory v.supplied v.closed online native direct world
  exact ⟨_,_,ran,same,v.lifetime deployed direct ran⟩

end FormalEVM.IR.Auto.Batch.Timed
