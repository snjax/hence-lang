import Hence.IR.Auto.Batch.JournalFunding
import Hence.IR.Auto.Batch.LeafRead

/-! Turn a checked ledger history into ready inputs for all of a client's
    read-only queries to that ledger. Each answer is predicted solely from
    the ledger DSL state at the end of that prefix. -/

namespace Hence.IR.Auto.Batch.Timed.Calls
open FrameProof
variable {σ : Type} {pre source : σ → EVM.Storage.State → Prop}
    {encode : σ → List Nat} {rt : EVM.Bytes} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {ts : List Remote.Hint}

theorem pricedRows.narrow (rows : pricedRows rt router source encode ds ts)
    (lift : ∀ {s t}, pre s t → source s t) : pricedRows rt router pre encode ds ts := by
  induction ds generalizing ts with
  | nil => cases ts <;> exact rows
  | cons _ _ ih =>
    cases ts with
    | nil => contradiction
    | cons _ _ =>
      refine ⟨?_, ih rows.2⟩
      intro j f a rate methods r budget code native hit allow ready rep
      exact rows.1 code native hit allow ready (lift rep)

theorem pricedRows.join {is js : List Nat} {us : List Remote.Hint}
    (left : pricedRows rt router pre encode (pick ds is) ts)
    (right : pricedRows rt router pre encode (pick ds js) us) :
    pricedRows rt router pre encode (pick ds (is ++ js)) (ts ++ us) := by
  rw [show pick ds (is ++ js) = pick ds is ++ pick ds js from List.filterMap_append]
  generalize pick ds is = xs at left ⊢
  induction xs generalizing ts with
  | nil => cases ts with | nil => exact right | cons => contradiction
  | cons _ _ ih =>
    cases ts with
    | nil => contradiction
    | cons _ _ => exact ⟨left.1,ih left.2⟩

end Hence.IR.Auto.Batch.Timed.Calls

namespace Hence.IR.Auto.Batch.JournalReplay.Participants
open World World.Execution ServiceReplay ProjectReplay AddressBook FrameProof
set_option maxHeartbeats 800000
attribute [local irreducible] World.Execution.run Creation.run

variable {Scope σ : Type}

/-- Every predicted read names the deployed ledger and a supported method.
    Only its DSL with the prefix state supplies the returned word. -/
inductive LeafReads (peer : Timed.Calls.ReadPeer Scope) (token caller : Address)
    (ledger : DSL.State) :
    Timed.Calls.Disposition σ → DSL.Fixed.Flow (DSL.Fixed.Result σ) → List DSL.Fixed.Header → Prop where
  | done {r : DSL.Fixed.Result σ} : LeafReads peer token caller ledger (.done r) (.done r) []
  | fail {rest : List DSL.Fixed.Header} : LeafReads peer token caller ledger (.denied []) .fail rest
  | query {out : Timed.Calls.Disposition σ} {req : DSL.Fixed.Request} {n : Nat}
      {k : DSL.Fixed.Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List DSL.Fixed.Header}
      (addr : req.target = token.val) (called : req.method ∈ peer.headers)
      (read : ∀ ans : Leaf.Result, peer.profile.spec.admits req.method.name
        {sender := caller.val, args := req.args, read := ledger, static := true} [] ans.1 ans.2 →
        ans.1.result = .success n)
      (tail : LeafReads peer token caller ledger out (k (.returned [n])) rest) :
      LeafReads peer token caller ledger out (.call req k) (req.method::rest)
  | blocked {req : DSL.Fixed.Request}
      {k : DSL.Fixed.Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)} {rest : List DSL.Fixed.Header}
      (addr : req.target = token.val) (called : req.method ∈ peer.headers)
      (enough : 2048 ≤ peer.profile.cap) (disabled : peer.Rejects caller ledger req) :
      LeafReads peer token caller ledger (.denied []) (.call req k) (req.method::rest)

variable {peer : Timed.Calls.ReadPeer Scope} {token owner : Address} {ledger : DSL.State}
    {scope : Scope} {c : Leaf.Catalog Unit} {k : State} {s : σ}
    {pre : σ → EVM.Storage.State → Prop} {encode : σ → List Nat}
    {ds : List (DSL.Fixed.Endpoint σ)} {rt : Bytes} {router : Bucket.Plan}
    {bs : List Timed.Calls.ReadEstimate}

theorem LeafReads.predict {r : Timed.Calls.Disposition σ} {prog methods}
    (same : c.profile = peer.profile.atScope scope)
    (start : (c.peer token ()).ready k ledger) (i : Request) (away : token ≠ i.frame.owner)
    (prediction : LeafReads peer token i.frame.owner ledger r prog methods) :
    peer.Predict (i.credit k) i.frame r prog methods := by
  obtain ⟨native,code,rep⟩ := start
  have ready : ∀ st : EVM.Storage.State, st.current = (project (i.credit k) token).current →
      peer.profile.repr scope ledger st := by
    intro st eq
    have carried := c.stable (k := st) rep (eq.trans (congrFun (i.slots k) token))
    rw [same] at carried
    exact carried
  rw [same] at code
  induction prediction with
  | done => exact .done
  | fail => exact .fail
  | query addr called read _ ih =>
    exact .query addr called native away ((congrFun (i.images k) token).trans code) ready read ih
  | blocked addr called enough disabled =>
    exact .blocked addr called native away ((congrFun (i.images k) token).trans code) ready enough disabled

def NextLeaf (encode : σ → List Nat) (peer : Timed.Calls.ReadPeer Scope) (token owner : Address)
    (ledger : DSL.State) (k : State) (s : σ)
    (d : DSL.Fixed.Endpoint σ) (b : Timed.Calls.ReadEstimate) :=
  NextFrame encode owner k d b fun i r => LeafReads peer token i.frame.owner ledger r
    (Remote.program d s (i.credit k) i.frame) b.methods

private theorem nextLeafRows {selected : List (DSL.Fixed.Endpoint σ)}
    (closed : Coverage.Closed pre encode ds) (gated : Gate.Screened rt)
    (native : World.Calls.precompile owner = false) (image : k.ledger.code owner = rt)
    (start : pre s (project k owner))
    (same : c.profile = peer.profile.atScope scope)
    (ready : (c.peer token ()).ready k ledger) (other : token ≠ owner)
    (rows : obligations (fun d b => ∃ hint : Remote.Hint,
      Timed.Calls.PricedFrame rt router pre encode d hint.2 ∧
      Timed.Calls.priceReadWith (Timed.Calls.priceSchedule peer.rate) router peer.headers
        d.header hint = some b) selected bs) :
    obligations (NextLeaf encode peer token owner ledger k s) selected bs := by
  induction selected generalizing bs with
  | nil => cases bs <;> exact rows
  | cons _ _ ih =>
    cases bs with
    | nil => contradiction
    | cons _ _ =>
      obtain ⟨⟨_,proof,price⟩,rest⟩ := rows
      refine ⟨nextFrame closed gated native image start ?_,ih rest⟩
      intro i r direct code normal hit allow opened rep depth predicted
      exact peer.runs proof price code normal hit allow opened rep depth
        (LeafReads.predict same ready i (by rw [direct.2]; exact other) predicted)

/-- All direct histories with covered executed prefixes use the same
    address book for the client and the ledger. The read profile and the
    history catalog agree even for a previously discarded ledger write. -/
def LeafAfter (init rt : Bytes) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (encode : σ → List Nat) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (requests : List Request)
    (catalog : Catalogs) (initial : DSL.State) {textScope : Type} (p : Dynamic.TextSource textScope)
    (accepts : ExceptionSet) (rejection : Rejects catalog accepts)
    (peer : Timed.Calls.ReadPeer Scope) (live : Leaf.Ledger.Domain → Scope)
    (indices : List Nat) (ts : List Remote.Hint) (bs : List Timed.Calls.ReadEstimate) : Prop :=
  peer.table rt router ds indices ts peer.profile.code = some bs ∧
  PrefixResult init rt encode pre peers txs roots token books requests fun who qs owner k s =>
    ∃ dom : Leaf.Ledger.Domain, dom.keys = pairs who ∧
      (catalog dom).profile = peer.profile.atScope (live dom) ∧
      let l := Leaf.Ledger.peerWithMiss (catalog dom) token () (rejection dom)
      ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t ∧
        obligations (NextLeaf encode peer token owner t k s) (pick ds indices) bs

variable {textScope : Type} {catalog : Catalogs} {initial : DSL.State}
  {p : Dynamic.TextSource textScope} {accepts : ExceptionSet} {rejection : Rejects catalog accepts}
  {init : Bytes} {peers : Images} {txs : List Transaction} {roots : List Root}
  {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ} {inv : σ → Prop}
  {groups : List (IR.Auto.Coverage.Group σ)} {books : List Book} {requests : List Request}
  {targets : σ → List Nat} {codes : List Bytes} {accounted : Accounting}
  {indices : List Nat} {ts : List Remote.Hint}

theorem leafAfter
    (active : FromActivation init rt plan ctor encode inv router ds groups pre
      targets codes accounted peers txs)
    (past : Certified init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection requests)
    {events : List DSL.Fixed.Event}
    (cert : Timed.Certified init rt plan ctor encode inv router events ds groups pre) (gated : Gate.Screened rt)
    (live : Leaf.Ledger.Domain → Scope)
    (same : ∀ dom, (catalog dom).profile = peer.profile.atScope (live dom))
    (distinct : rt ≠ peer.profile.code)
    (proofs : Timed.Calls.pricedRows rt router pre encode (pick ds indices) ts)
    (costs : peer.table rt router ds indices ts peer.profile.code = some bs) :
    LeafAfter init rt router ds encode pre peers txs roots token books requests
      catalog initial p accepts rejection peer live indices ts bs := by
  refine ⟨costs,prefixResult active past cert ?_⟩
  intro d _ who qs _ k s _ native image state _ _ leaf
  obtain ⟨dom,keys,_,t,path,ready⟩ := leaf
  have other : token ≠ d.request.addr := by
    intro sameAddress
    have installed : k.ledger.code token = (catalog dom).profile.code := ready.2.1
    rw [sameAddress,image,same dom] at installed
    exact distinct installed
  exact ⟨dom,keys,same dom,t,path,ready,nextLeafRows cert.closed gated native image state (same dom)
    ready other (peer.table_funded proofs costs)⟩

end Hence.IR.Auto.Batch.JournalReplay.Participants
