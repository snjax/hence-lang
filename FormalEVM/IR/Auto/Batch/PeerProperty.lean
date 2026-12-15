import FormalEVM.IR.Auto.Batch.Property
import FormalEVM.IR.Auto.ExternalLifetime

/-! Lift Fixed API properties to deployed contracts with supported nested
calls. Peer support is checked against the installed code map. It ensures
execution has a result, without imposing any law on the peer's replies. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv P : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {measure : σ → Nat} {ord : DSL.Property.Order}

/-- The same support condition as `TotalWithPeers` suffices. Exact storage
and the property hold at all frame boundaries, including failed calls. -/
def ExactPeerProperty (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop)
    (P : σ → Prop) (measure : σ → Nat) (ord : DSL.Property.Order) :=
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
        Explains (fun w x => Online r.addr rt (WithExact encode ready) w x ∧ P x)
          (Measured router ds groups encode measure ord) calls
          (Creation.activate r.addr code s peers op) a receipts final b ∧
        Online r.addr rt (WithExact encode ready) final b ∧ P b ∧ DSL.Fixed.History ds a b ∧
        Exact (encode b) (project final r.addr) ∧ final.ledger.state.transient r.addr 0 = 0

theorem Certified.peerProperty
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (total : TotalWithPeers init rt plan ctor encode inv router ds groups ready)
    (methods : DSL.Fixed.Property.Claim P ds measure ord) (initial : ∀ s, inv s → P s) :
    ExactPeerProperty init rt plan ctor encode inv router ds groups ready P measure ord := by
  intro r data code s fee peers op calls deployed native direct supported
  obtain ⟨outs,last,run,images,zero,len,img,start,stop,source,slots,good,path,post,hist,storage,free⟩ :=
    total peers op calls deployed native direct supported
  have base : Exact (encode start) (project (Creation.activate r.addr code s peers op) r.addr) := by
    unfold Exact
    rw [Creation.activated.2]
    exact slots
  obtain ⟨steps,result⟩ := measuredSeries (exactSeries path certified.width direct base) methods
    (initial _ good)
  exact ⟨outs,last,run,images,zero,len,img,start,stop,source,slots,good,steps,
    ⟨post.1,post.2,storage⟩,result,hist,storage,free⟩

end FormalEVM.IR.Auto.Batch.Timed
