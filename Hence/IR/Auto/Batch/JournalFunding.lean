import Hence.IR.Auto.Batch.JournalBook
import Hence.IR.Auto.Batch.ReadEstimates

/-! Use a checked history as the starting point for a funded Fixed call.
The history and predicted path share token books. The next EVM receipt
is a conclusion, including when the request pays transaction fees. -/
namespace Hence.IR.Auto.Batch.JournalReplay.Participants
open World World.Execution ServiceReplay ProjectReplay AddressBook

def coins (books : List Book) : Timed.Calls.Peers := fun x => ∃ b ∈ books, x = b.token

def coinKeys (who : List Nat) : Timed.Calls.Keys := fun _ => Token.tracked (cells who)

/-- Each predicted balance is read from a book reached from that token's
    deployment along the very same journal, including discarded frames. -/
def AccountsAt (who : List Nat) (books : List Book) (qs : List RecordedCall)
    (book : Timed.Calls.Books) :=
  ∀ x, coins books x → ∃ b ∈ books, x = b.token ∧
    Sequence (TokenPeers.peer x (coinKeys who x))
      (DSL.Examples.Token.deployed b.creator.val) qs (book x)

theorem coinBooks {owner : Address} {books : List Book} {who : List Nat}
    {j k : State} {qs : List RecordedCall}
    (sites : ∀ b ∈ books, b.token ≠ owner ∧ World.Calls.precompile b.token = false)
    (past : ∀ b ∈ books, TokenPeers.AccountedOn (cells who) b.token b.creator j qs k) :
    ∃ book, AccountsAt who books qs book ∧
      Timed.Calls.Ready (coins books) (coinKeys who) owner k book := by
  classical
  have each : ∀ x, ∃ v : DSL.State, coins books x →
      (∃ b ∈ books, x = b.token ∧ Sequence (TokenPeers.peer x (coinKeys who x))
        (DSL.Examples.Token.deployed b.creator.val) qs v) ∧
      TokenPeers.ready x (coinKeys who x) k v := by
    intro x
    by_cases h : coins books x
    · obtain ⟨b,mem,rfl⟩ := h
      obtain ⟨v,path,rep⟩ := (past b mem).2.2.2
      exact ⟨v,fun _ => ⟨⟨b,mem,rfl,path⟩,rep⟩⟩
    · exact ⟨fun _ => 0,fun hx => False.elim (h hx)⟩
  refine ⟨fun x => Classical.choose (each x),fun x hx =>
    (Classical.choose_spec (each x) hx).1,?_⟩
  rintro _ ⟨b,mem,rfl⟩
  exact ⟨(sites b mem).1,(sites b mem).2,
    (Classical.choose_spec (each b.token) ⟨b,mem,rfl⟩).2⟩

theorem creditReady {ps keys owner k book} (start : Timed.Calls.Ready ps keys owner k book)
    (i : Request) : Timed.Calls.Ready ps keys owner (i.credit k) book := by
  intro x mem
  obtain ⟨away,native,code,live,rep⟩ := start x mem
  refine ⟨away,native,(congrFun (i.images k) x).trans code,live,?_⟩
  intro c hc
  exact (congrFun (congrFun (i.slots k) x) c.slot).trans (rep c hc)

open FrameProof
attribute [local irreducible] World.Execution.run Creation.run
set_option maxHeartbeats 600000

variable {σ : Type} {pre readPre : σ → EVM.Storage.State → Prop} {encode : σ → List Nat}
  {ds : List (DSL.Fixed.Endpoint σ)} {rt : Bytes} {router : Bucket.Plan} {owner : Address}
  {hs : List DSL.Fixed.Header} {k : State} {s : σ} {ps : Timed.Calls.Peers}
  {keys : Timed.Calls.Keys} {book : Timed.Calls.Books} {bs : List Timed.Calls.ReadEstimate}

/-- A valid input with a funded frame and a successful DSL prediction
    returns exactly the predicted bytes in the next journal entry. -/
def NextDirect (owner : Address) (k : State) (d : DSL.Fixed.Endpoint σ)
    (limit : Nat) (predict : Request → DSL.Fixed.Result σ → Prop) :=
  ∀ (i : Request) (r : DSL.Fixed.Result σ),
    Coverage.Direct owner i.frame → i.opening.isSome = true → i.payable k →
    ((!d.header.view) = true → i.frame.readOnly = false) →
    Region.sig (World.Pure.input i.frame) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input i.frame) → limit ≤ i.frame.gas →
    predict i r →
    ∃ o, driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      o.exit.success = true ∧ o.exit = .returned (FrameProof.payload r.values)

def NextFrame (owner : Address) (k : State) (d : DSL.Fixed.Endpoint σ)
    (b : Timed.Calls.ReadEstimate) (predict : Request → DSL.Fixed.Result σ → Prop) :=
  NextDirect owner k d b.frame predict

def NextRead (owner : Address) (hs : List DSL.Fixed.Header) (ps : Timed.Calls.Peers)
    (keys : Timed.Calls.Keys) (book : Timed.Calls.Books) (k : State) (s : σ)
    (d : DSL.Fixed.Endpoint σ) (b : Timed.Calls.ReadEstimate) :=
  NextFrame owner k d b fun i r => Timed.Calls.PredictedReads hs ps keys book r
    (Remote.program d s (i.credit k) i.frame) b.methods

private theorem fresh {i : Request} (start : i.opening.isSome = true) (k : State) :
    (i.credit k).ledger.state.transient i.frame.owner 0 = 0 ∧ (i.credit k).depth = 0 := by
  obtain ⟨op,h⟩ := Option.isSome_iff_exists.mp start
  unfold Request.credit World.Calls.Ledger.transfer
  dsimp only
  split <;> simp [Request.before,Invocation.enter,h,Opening.enter]

/-- The journal opening, sender payment, frame envelope and receipt are
    common to all direct calls. Only the prediction and tariff vary. -/
theorem nextDirect {d : DSL.Fixed.Endpoint σ} {limit : Nat}
    {predict : Request → DSL.Fixed.Result σ → Prop}
    (closed : Coverage.Closed pre encode ds) (gated : Gate.Screened rt)
    (native : World.Calls.precompile owner = false) (image : k.ledger.code owner = rt)
    (start : pre s (project k owner))
    (fund : ∀ (i : Request) r, Coverage.Direct owner i.frame →
      (i.credit k).ledger.code i.frame.codeAt = rt → World.Calls.precompile i.frame.codeAt = false →
      Region.sig (World.Pure.input i.frame) = FixedEntry.tag d.header →
      Region.allowed d.header.size (World.Pure.input i.frame) →
      Remote.Ready (i.credit k) i.frame (!d.header.view) →
      pre s (project (i.credit k) i.frame.owner) → (i.credit k).depth + 1 ≤ 1024 →
      predict i r → Remote.Reserve.Runs (fun gas => World.Execution.run (i.credit k) {i.frame with gas})
        limit (fun o => o.exit = .returned (FrameProof.payload r.values))) :
    NextDirect owner k d limit predict := by
  intro i r direct opened pay write hit allow enough prediction
  obtain ⟨free,depth⟩ := fresh opened k
  have code : (i.credit k).ledger.code i.frame.codeAt = rt := by
    rw [i.images,direct.1,image]
  have ready : Remote.Ready (i.credit k) i.frame (!d.header.view) :=
    ⟨free,write,fun _ => by rw [i.images,direct.2,image]; exact gated⟩
  have rep : pre s (project (i.credit k) i.frame.owner) := by
    rw [direct.2]
    exact closed.openTxn start (congrFun (i.slots k) owner)
  have funded := fund i r direct code (by rw [direct.1,native]) hit allow ready rep
    (by rw [depth]; decide) prediction
  obtain ⟨o,ran,ok,returned⟩ := funded i.frame.gas enough
  change World.Execution.run (i.credit k) i.frame = some o at ran
  exact ⟨o,by simp [driveJournal,pay,ran],ok,returned⟩

theorem nextFrame {d : DSL.Fixed.Endpoint σ} {b : Timed.Calls.ReadEstimate}
    {predict : Request → DSL.Fixed.Result σ → Prop}
    (closed : Coverage.Closed pre encode ds) (gated : Gate.Screened rt)
    (native : World.Calls.precompile owner = false) (image : k.ledger.code owner = rt)
    (start : pre s (project k owner))
    (fund : ∀ (i : Request) r, Coverage.Direct owner i.frame →
      (i.credit k).ledger.code i.frame.codeAt = rt → World.Calls.precompile i.frame.codeAt = false →
      Region.sig (World.Pure.input i.frame) = FixedEntry.tag d.header →
      Region.allowed d.header.size (World.Pure.input i.frame) →
      Remote.Ready (i.credit k) i.frame (!d.header.view) →
      pre s (project (i.credit k) i.frame.owner) → (i.credit k).depth + 1 ≤ 1024 →
      predict i r → Remote.Reserve.Runs (fun gas => World.Execution.run (i.credit k) {i.frame with gas})
        b.frame (Timed.Calls.Returned (Remote.Agrees encode d.header (project (i.credit k) i.frame.owner)) r)) :
    NextFrame owner k d b predict := by
  apply nextDirect closed gated native image start
  intro i r direct code normal hit allow ready rep depth prediction gas enough
  obtain ⟨o,ran,ok,_,_,returned,_,raw,_⟩ :=
    fund i r direct code normal hit allow ready rep depth prediction gas enough
  exact ⟨o,ran,ok,returned.trans (congrArg _ raw)⟩

private theorem nextRead {hint : Remote.Hint} {d : DSL.Fixed.Endpoint σ}
    {b : Timed.Calls.ReadEstimate}
    (closed : Coverage.Closed pre encode ds)
    (narrow : ∀ {a t}, pre a t → readPre a t)
    (gated : Gate.Screened rt) (effects : TokenPeer.Effects hs Token.code)
    (native : World.Calls.precompile owner = false) (image : k.ledger.code owner = rt)
    (start : pre s (project k owner)) (initial : Timed.Calls.Ready ps keys owner k book)
    (proof : Timed.Calls.ReadFunded rt router readPre encode d hint.2)
    (price : Timed.Calls.priceRead router hs d.header hint = some b) :
    NextRead owner hs ps keys book k s d b := by
  apply nextFrame closed gated native image start
  intro i r direct code normal hit allow ready rep depth prediction
  have coinsAt : Timed.Calls.Ready ps keys i.frame.owner (i.credit k) book := by
    rw [direct.2]
    exact creditReady initial i
  exact Timed.Calls.ReadEstimate.runs proof price code normal hit allow ready (narrow rep)
    coinsAt depth effects prediction

private theorem nextRows {selected : List (DSL.Fixed.Endpoint σ)}
    (closed : Coverage.Closed pre encode ds)
    (narrow : ∀ {a t}, pre a t → readPre a t)
    (gated : Gate.Screened rt) (effects : TokenPeer.Effects hs Token.code)
    (native : World.Calls.precompile owner = false) (image : k.ledger.code owner = rt)
    (start : pre s (project k owner)) (initial : Timed.Calls.Ready ps keys owner k book)
    (rows : obligations (fun d b => ∃ hint : Remote.Hint,
      Timed.Calls.ReadFunded rt router readPre encode d hint.2 ∧
      Timed.Calls.priceRead router hs d.header hint = some b) selected bs) :
    obligations (NextRead owner hs ps keys book k s) selected bs := by
  induction selected generalizing bs with
  | nil => cases bs <;> exact rows
  | cons _ _ ih =>
    cases bs with
    | nil => contradiction
    | cons _ _ =>
      obtain ⟨⟨_,proof,price⟩,rest⟩ := rows
      exact ⟨nextRead closed narrow gated effects native image start initial proof price,ih rest⟩

/-- The selected run determines only a finite address set. For *every*
    direct request list, inspect its executed prefix. Whenever that prefix
    fits the set, all priced methods can start from the same client and
    token models. No successful receipt or final journal is an input. -/
def PrefixResult (init rt : Bytes) (encode : σ → List Nat) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (requests : List Request)
    (claim : List Nat → List RecordedCall → Address → State → σ → Prop) : Prop :=
  ∃ a trace last, deploy ((init,rt)::peers) txs roots = some a ∧
    driveJournal a.entry requests = some (trace,last) ∧
    let who := infer token books trace
    ready who books = true ∧ direct a requests = true ∧ inBook who token books trace = true ∧
    ∀ xs, direct a xs = true →
      let (qs,k) := inspect a.entry xs
      inBook who token books qs = true →
      ∃ s, pre s (project k a.client.target) ∧
        Timed.Exact (encode s) (project k a.client.target) ∧ claim who qs a.client.target k s

def ReadAfter (init rt : Bytes) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (encode : σ → List Nat) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (requests : List Request)
    (hs : List DSL.Fixed.Header) (indices : List Nat) (ts : List Remote.Hint)
    (bs : List Timed.Calls.ReadEstimate) : Prop :=
  Timed.Calls.readEstimates rt router ds indices ts Token.code hs = some bs ∧
  PrefixResult init rt encode pre peers txs roots token books requests fun who qs owner k s =>
    ∃ book, AccountsAt who books qs book ∧
      Timed.Calls.Ready (coins books) (coinKeys who) owner k book ∧
      obligations (NextRead owner hs (coins books) (coinKeys who) book k s) (pick ds indices) bs

variable {scope : Type} {token : Address} {catalog : Catalogs} {initial : DSL.State}
  {p : Dynamic.TextSource scope} {accepts : ExceptionSet} {rejection : Rejects catalog accepts}
  {init : Bytes} {peers : Images} {txs : List Transaction} {roots : List Root}
  {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ} {inv : σ → Prop}
  {groups : List (IR.Auto.Coverage.Group σ)} {books : List Book} {requests : List Request}
  {targets : σ → List Nat} {codes : List Bytes} {accounted : Accounting}
  {indices : List Nat} {ts : List Remote.Hint}

theorem prefixResult
    {claim : List Nat → List RecordedCall → Address → State → σ → Prop}
    (active : FromActivation init rt plan ctor encode inv router ds groups pre
      targets codes accounted peers txs)
    (past : Certified init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection requests)
    (closed : Coverage.Closed pre encode ds)
    (applyClaim : ∀ d, locate ((init,rt)::peers) txs = some d →
      ∀ who qs j (k : State) s, World.Calls.precompile d.request.addr = false →
      k.ledger.code d.request.addr = rt → pre s (project k d.request.addr) →
      (∀ b ∈ books, TokenPeers.AccountedOn (cells who) b.token b.creator j qs k) →
      (∃ dom : Leaf.Ledger.Domain, dom.keys = pairs who ∧
        (catalog dom).profile.spec = p.program.runtime ∧
        let l := Leaf.Ledger.peerWithMiss (catalog dom) token () (rejection dom)
        ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t) →
      claim who qs d.request.addr k s) :
    PrefixResult init rt encode pre peers txs roots token books requests claim := by
  obtain ⟨a,item,image,network,trace,last,ran,valid,directRun,coveredRun,_,all⟩ := past
  obtain ⟨d,t,fee,_,found,native,created,_⟩ := active
  have links : a.client.target = d.request.addr ∧ item = client d init rt t fee := by
    have deployed := image
    simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
    split at deployed
    · cases deployed
    split at deployed
    · cases deployed
    cases Option.some.inj deployed
    exact ⟨rfl,(List.cons.inj network).1.symm⟩
  refine ⟨a,trace,last,image,ran,valid,directRun,coveredRun,?_⟩
  intro xs directAll
  cases seen : inspect a.entry xs with
  | mk qs k =>
    intro covered
    obtain ⟨past,_,eq,played,_⟩ := inspect.sound seen
    rw [eq,direct,List.all_append,Bool.and_eq_true] at directAll
    obtain ⟨projected,accounts,leaf⟩ := all past qs k directAll.1 played covered
    have live := projected.2.1.1 item (by rw [network]; exact .head _)
    obtain ⟨_,_,_,_,result,same⟩ := projected.2.2 item (.head _)
    obtain ⟨_,_,_,s,_,_,_,_,_,_,_,rep,exactEnd,_⟩ := result
    have owner : item.target = a.client.target := by rw [links.1,links.2]; rfl
    have code : item.image = rt := by rw [links.2]; rfl
    rw [owner,code] at live
    rw [owner] at same
    have state : pre s (project k a.client.target) := closed.openTxn rep same
    refine ⟨s,state,same.trans exactEnd,?_⟩
    rw [links.1] at state live ⊢
    exact applyClaim d found _ qs a.entry k s native live state accounts leaf

theorem readAfter
    (active : FromActivation init rt plan ctor encode inv router ds groups pre
      targets codes accounted peers txs)
    (origins : seeds ((init,rt)::peers) txs books = true)
    (past : Certified init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection requests)
    (closed : Coverage.Closed pre encode ds)
    (narrow : ∀ {a t}, pre a t → readPre a t)
    (gated : Gate.Screened rt) (effects : TokenPeer.Effects hs Token.code)
    (proofs : Timed.Calls.readRows rt router readPre encode (pick ds indices) ts)
    (costs : Timed.Calls.readEstimates rt router ds indices ts Token.code hs = some bs) :
    ReadAfter init rt router ds encode pre peers txs roots token books requests hs indices ts bs := by
  refine ⟨costs,prefixResult active past closed ?_⟩
  intro d found who qs j k s native live state accounts _
  have sites : ∀ b ∈ books, b.token ≠ d.request.addr ∧ World.Calls.precompile b.token = false := by
    simp only [seeds,found,Option.any_some] at origins
    intro b mem
    have seed := List.all_eq_true.mp origins b mem
    obtain ⟨ne,_,peer,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp seed).1
    exact ⟨ne,peer⟩
  obtain ⟨book,paths,start⟩ := coinBooks sites accounts
  exact ⟨book,paths,start,nextRows closed narrow gated effects native live state start
    (Timed.Calls.readEstimates_funded proofs costs)⟩

end Hence.IR.Auto.Batch.JournalReplay.Participants
