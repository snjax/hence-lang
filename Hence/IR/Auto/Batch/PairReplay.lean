import Hence.IR.Auto.Batch.PairScope
import Hence.IR.Auto.Batch.LocalSeries

/-! Close the key assumptions for one exact list of direct requests.
The same invocation list, including rejections and duplicates, is used for
the EVM execution and the source receipts. Gas, static mode and transaction
boundaries remain universally quantified by call position. -/
namespace Hence.IR.Auto.Batch.PairReplay
open EVM World.Execution DSL.Fixed FrameProof Coverage PairHistory

structure Settings where
  gas : Nat
  readOnly : Bool
  opening : Option Opening

def calls (addr : World.Address) (qs : List PairScope.Request) (env : Nat → Settings) :=
  qs.mapIdx fun i q => Invocation.mk
    ⟨addr,addr,q.sender,q.value,q.data,(env i).gas,(env i).readOnly⟩ (env i).opening

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {guarded : Bool}
    {P : Context → List Nat → σ → Prop} {qs : List PairScope.Request}

def Result (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (guarded : Bool)
    (P : Context → List Nat → σ → Prop) (qs : List PairScope.Request) :=
  let live := PairScope.scope (PairScope.collect ds r w (qs.map PairScope.probe))
  LP.Separate live ∧
    ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (env : Nat → Settings),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    let trace := calls request.addr qs env
    (∀ i ∈ trace, Covers ds r w live i.frame) ∧
    PropertyOutcome code plan ctor slots pairs safe p events ds gs r w guarded P
      request data runtime s peers op trace live

theorem verify (run : PropertyResult boot code plan ctor slots pairs safe p events ds gs r w guarded P)
    (localOnly : NoPeers ds gs)
    (ok : PairScope.check (fun k => LP.limit k.1 k.2)
      (PairScope.collect ds r w (qs.map PairScope.probe)) = true) :
    Result boot code plan ctor slots pairs safe p events ds gs r w guarded P qs := by
  have sep := PairScope.separate ok
  refine ⟨sep, ?_⟩
  intro request data runtime s fee peers op env deployed native trace
  have direct : ∀ i ∈ trace, Direct request.addr i.frame := by
    intro i mem
    obtain ⟨_,_,rfl⟩ := List.mem_mapIdx.mp mem
    exact ⟨rfl,rfl⟩
  suffices cover : ∀ i ∈ trace, Covers ds r w
      (PairScope.scope (PairScope.collect ds r w (qs.map PairScope.probe))) i.frame from
    ⟨cover,run peers op trace _ deployed native direct sep cover (localOnly _ _ _ _ _)⟩
  intro i mem
  obtain ⟨n,h,rfl⟩ := List.mem_mapIdx.mp mem
  exact PairScope.covers (PairScope.probe qs[n]) (List.mem_map_of_mem (List.getElem_mem h))

end Hence.IR.Auto.Batch.PairReplay
