import FormalEVM.IR.Auto.Batch.Meaning
import FormalEVM.IR.Auto.SourceHistory
import FormalEVM.IR.Auto.Progress

/-! Link a checked fresh deployment to the first runtime transaction and all
subsequent supported frames. A block timestamp and the initial warm sets come
from the transaction dispatcher. Creation.run is a standalone, fresh-address
creation model. The caller supplies the other accounts at first use. -/
namespace FormalEVM.World.Execution.Creation

/-- Place the created persistent image in a world of peers and open a new
transaction. No writes, transient values, logs or access flags from another
transaction are reused as the newly deployed contract's storage. -/
def activate (addr : Address) (code : Bytes) (s : EVM.Storage.State)
    (peers : Calls.Ledger Accounts) (opening : Opening) : State :=
  let live := {peers.state with current := fun a =>
    if a = addr then s.current else peers.state.current a}
  opening.enter {ledger := {peers with
      state := live
      code := fun a => if a = addr then code else peers.code a
      nonce := fun a => if a = addr then 1 else peers.nonce a}}

variable {addr : Address} {code : Bytes} {s : EVM.Storage.State}
    {peers : Calls.Ledger Accounts} {opening : Opening}

theorem activated :
    (activate addr code s peers opening).ledger.code addr = code ∧
    (project (activate addr code s peers opening) addr).current = s.current := by
  simp [activate,Opening.enter,project]

theorem others {other : Address} (ne : other ≠ addr) :
    (activate addr code s peers opening).ledger.code other = peers.code other ∧
    (project (activate addr code s peers opening) other).current = peers.state.current other ∧
    (activate addr code s peers opening).ledger.nonce other = peers.nonce other := by
  simp [activate,Opening.enter,project,ne]

end FormalEVM.World.Execution.Creation

namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution Coverage DSL.Fixed

variable {σ : Type} {ctor : Constructor σ} {plan : Plan} {init rt : Bytes}
    {encode : σ → List Nat} {inv : σ → Prop} {ready : σ → Storage.State → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {s : Storage.State}
    {calls : List Invocation} {receipts : List Outcome} {final : State}

/-- A fixed storage width allows the zero-default guarantee to survive
reverts, successful calls and transaction boundaries. -/
theorem Exact.after {a b : σ} {t : Storage.State}
    (width : ∀ x y, (encode x).length = (encode y).length)
    (base : Exact (encode a) s) (write : Applied encode s b t) :
    Exact (encode b) t := by
  unfold Exact at *
  unfold Applied at write
  rw [write, base]
  funext i
  simp only [FrameProof.overlay]
  by_cases h : i < (encode b).length
  · rw [List.getElem?_eq_getElem h]; rfl
  · have outside := Nat.le_of_not_gt h
    rw [List.getElem?_eq_none (show (encode a).length ≤ i by rwa [width a b])]
    rfl

theorem Exact.preserved {addr : World.Address} {j : State} {a b : σ}
    (width : ∀ x y, (encode x).length = (encode y).length)
    (start : Exact (encode a) (project j addr)) (free : j.ledger.state.transient addr 0 = 0)
    (direct : ∀ i ∈ calls, Direct addr i.frame)
    (path : Explains (Online addr rt ready) (Step ds encode) calls j a receipts final b) :
    Exact (encode b) (project final addr) ∧ final.ledger.state.transient addr 0 = 0 := by
  induction path with
  | nil => exact ⟨start,free⟩
  | @cons i rest j a o next _ _ _ _ _ _ step _ ih =>
    have own := (direct i (by simp)).2
    have same : Exact (encode a) (project (i.enter j) addr) := by
      unfold Invocation.enter
      split <;> exact start
    apply ih _ _ (fun k h => direct k (by simp [h]))
    · cases step with
      | abort _ back => exact back.symm ▸ same
      | commit _ _ _ _ _ _ _ _ change _ =>
        rw [own] at change
        exact same.after width change
    · cases step with
      | abort _ back =>
        rw [back]
        unfold Invocation.enter
        split
        · exact free
        · rfl
      | commit _ _ _ _ _ _ _ _ _ release => rwa [own] at release

/-- Replayable obligations. All deployment, history and exact-slot conclusions
below are generic, including the link between the two code images. -/
structure Certified (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (ready : σ → Storage.State → Prop) : Prop where
  constructor : Verified init rt plan ctor encode inv
  runtime : Complete rt router encode events ds groups
  supplied : Supplied ready encode groups
  closed : Closed ready encode ds
  establish : ∀ {a s}, inv a → FrameProof.Fits encode a s → s.Valid → ready a s
  width : ∀ x y, (encode x).length = (encode y).length

/-- The deployment and every supported direct frame, including failed
transactions. No prior assumption on the initial storage or runtime code. -/
def Lifetime (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop) :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      {peers : World.Calls.Ledger Accounts} {op : Opening}
      {calls : List Invocation} {receipts : List Outcome} {final : State},
    Creation.run (init ++ data) r = .created code s fee →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    series calls (Creation.activate r.addr code s peers op) = some (receipts,final) →
    r.value = 0 ∧ data.length = 32*plan.types.length ∧ code = rt ∧
    ∃ a b, invoke ctor r (decode plan.types.length data) = .done a ∧
      Exact (encode a) s ∧ inv a ∧
      Explains (Online r.addr rt ready) (StrictStep router ds groups encode) calls
        (Creation.activate r.addr code s peers op) a receipts final b ∧
      Online r.addr rt ready final b ∧ DSL.Fixed.History ds a b ∧
      Exact (encode b) (project final r.addr) ∧ final.ledger.state.transient r.addr 0 = 0

theorem Certified.lifetime
    (v : Certified init rt plan ctor encode inv router events ds groups ready) :
    Lifetime init rt plan ctor encode inv router ds groups ready := by
  intro r data code s fee peers op calls receipts final deployed direct actual
  obtain ⟨empty,size,img,a,source,slots,valid,good⟩ := v.constructor.deployed deployed
  obtain ⟨image,current⟩ := Creation.activated (addr := r.addr) (code := code) (s := s)
    (peers := peers) (opening := op)
  have start := v.establish good slots.fits valid
  have online : Online r.addr rt ready (Creation.activate r.addr code s peers op) a :=
    ⟨image.trans img,v.closed.openTxn start current⟩
  obtain ⟨b,steps,post⟩ := v.runtime.strictHistory v.supplied v.closed online direct actual
  have changes := projectStrict steps
  exact ⟨empty,size,img,a,b,source,slots,good,steps,post,sourceHistory changes,
    Exact.preserved v.width (current.trans slots) rfl direct changes⟩

end FormalEVM.IR.Auto.Batch.Timed
