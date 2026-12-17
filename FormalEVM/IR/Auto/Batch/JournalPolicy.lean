import FormalEVM.IR.Auto.Batch.JournalProbe
import FormalEVM.IR.Auto.Batch.JournalWriter

/-! Tie each provider call to its own execution prefix. No caller-supplied
    intermediate ledger, receipt, issuer, fields or child answers are used. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof ProjectReplay
attribute [local irreducible] World.Execution.run Creation.run Token.Cell.key Token.Cell.slot

/-- Recover the prefix that led to a particular recorded frame. Retain
    the admission of that prefix, including its actual gas settlement. -/
theorem callPrefix {j k : State} {xs : List Request} {qs : List RecordedCall}
    {net : List Bundle.Item} {allowed check : Domain}
    (fit : ServiceRoots.Admits net allowed check j xs) (ran : driveJournal j xs = some (qs,k))
    {q : RecordedCall} (mem : q ∈ qs) :
    ∃ past i later prior mid o, xs = past ++ i :: later ∧
      ServiceRoots.Admits net allowed check j past ∧ driveJournal j past = some (prior,mid) ∧
      i.payable mid ∧ i.frame.codeAt = i.frame.owner ∧ check (i.credit mid) i.frame ∧
      World.Execution.run (i.credit mid) i.frame = some o ∧ q = i.record mid o := by
  induction xs generalizing j qs with
  | nil =>
    simp only [driveJournal, Option.some.injEq, Prod.mk.injEq] at ran
    rw [← ran.1] at mem
    contradiction
  | cons i rest ih =>
    obtain ⟨pay,site,own,ok,cov,tail⟩ := fit
    rw [driveJournal,ite_eq_right (fun h => h pay)] at ran
    obtain ⟨o,actual,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨rs,z⟩,play,eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    rcases List.mem_cons.mp mem with rfl|inside
    · exact ⟨[],i,rest,[],j,o,rfl,trivial,rfl,pay,own,cov,actual,rfl⟩
    obtain ⟨past,v,later,prior,mid,u,joined,fit,earlier,h⟩ := ih (tail _ actual) play inside
    refine ⟨i::past,v,later,i.record j o::prior,mid,u,by rw [joined]; rfl,
      ⟨pay,site,own,ok,cov,?_⟩,?_,h⟩
    · intro a result
      cases Option.some.inj (actual.symm.trans result)
      exact fit
    · simp [driveJournal,pay,actual,earlier]

variable {σ scope : Type} {init rt code : Bytes} {plan : Timed.Plan}
    {ctor : DSL.Fixed.Constructor σ} {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {peers : Images} {txs : List Transaction}
    {roots : List Root} {token : Address} {books : List Book} {catalog : Catalogs}
    {p : Dynamic.TextSource scope} {initial : DSL.State}
    {accepts : EVM.Input → Prop} {field : σ → Nat}

/-- The exact pool state at each root, and every nested view on that state.
    The writer's *actual* issuer slot determines whether this is our getter. -/
def QueryWriterStep (a : Deployment) (xs : List Request) (q : RecordedCall)
    (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ)) (groups : List (IR.Auto.Coverage.Group σ))
    (encode : σ → List Nat) (pre : σ → EVM.Storage.State → Prop) (inv : σ → Prop)
    (code : Bytes) (p : Dynamic.TextSource scope) (accepts : EVM.Input → Prop) (field : σ → Nat) :=
  let pool := a.client.target
  ∃ past i later prior mid startState b, xs = past ++ i :: later ∧
    driveJournal a.entry past = some (prior,mid) ∧ q = i.record mid q.receipt ∧
    inv startState ∧ DSL.Fixed.History ds startState b ∧ pre b (project mid pool) ∧
    Timed.Exact (encode b) (project q.entry pool) ∧ q.entry.ledger.code q.frame.owner = code ∧
    Gate.Intact pool q.entry.ledger q.receipt.pending.ledger ∧
    Watched (fun z g t => Query.Snapshot pool q.entry.ledger z g t ∧
      (IR.Auto.Coverage.Direct pool g →
        ∃ y, IR.Auto.Coverage.StrictStep router ds groups encode z b g t y))
      q.entry (start q.entry q.frame) q.receipt ∧
    (accepts (World.Pure.input q.frame) → q.before.current p.key = pool.val →
      Dynamic.Queried pool q.frame.owner q.frame.sender (Dynamic.payload p.owner)
        (Gate.locked q.entry pool) (field b) q.receipt)

/-- A single execution supplies both sides of every dialogue. The view and
    authorization results do not require disjoint keys or writer coverage.
    Those premises are needed only to follow the writer's whole DSL state. -/
def QueryWriterHistory (d : Option Deployment) (router : Bucket.Plan)
    (ds : List (DSL.Fixed.Endpoint σ)) (groups : List (IR.Auto.Coverage.Group σ))
    (encode : σ → List Nat) (pre : σ → EVM.Storage.State → Prop) (inv : σ → Prop)
    (token : Address) (code : Bytes) (books : List Book) (catalog : Catalogs) (initial : DSL.State)
    (p : Dynamic.TextSource scope) (accepts : EVM.Input → Prop) [∀ i, Decidable (accepts i)]
    (field : σ → Nat) :=
  ∀ a, d = some a → ∀ xs qs k,
    ServiceRoots.Admits a.network (fun _ _ => True) Coverage.Ordinary a.entry xs →
    driveJournal a.entry xs = some (qs,k) →
    (∀ q ∈ qs, q.frame.owner = token →
      QueryWriterStep a xs q router ds groups encode pre inv code p accepts field) ∧
    (ledgerKeys [token] books qs = true →
      ∃ dom : Leaf.Ledger.Domain, dom.keys = Leaf.Ledger.collect token (visits qs) ∧
        (coversWriter (catalog dom) token accepts qs = true →
          Written (catalog dom) token initial p accepts qs k))

theorem queryWriterHistory [∀ i, Decidable (accepts i)]
    (query : QueriesFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots
      token code (Dynamic.Policy accepts p.key p.owner field))
    (writer : Writable (deploy ((init,rt)::peers) txs roots) token books catalog initial p accepts) :
    QueryWriterHistory (deploy ((init,rt)::peers) txs roots) router ds groups encode pre inv
      token code books catalog initial p accepts field := by
  intro a image xs qs k fit played
  constructor
  · obtain ⟨d,s,fee,found,made,policies⟩ := query
    simp only [deploy,bind,Option.bind,pure,Pure.pure,found,made] at image
    split at image <;> try contradiction
    split at image <;> try contradiction
    cases Option.some.inj image
    intro q mem own
    obtain ⟨past,i,later,prior,mid,o,joined,admitted,ran,pay,direct,cov,actual,rfl⟩ :=
      callPrefix fit played mem
    obtain ⟨_,_,x,b,run,_,valid,history,state,exactState,img,policy,nested⟩ := policies {} past admitted
    cases Option.some.inj (ran.symm.trans run)
    change i.frame.owner = token at own
    have target := direct.trans own
    obtain ⟨_,child,intact,watched⟩ := nested i own target pay cov
    cases Option.some.inj (actual.symm.trans child)
    refine ⟨past,i,later,prior,mid,x,b,joined,ran,rfl,valid,history,state,?_,?_,intact,watched,?_⟩
    · unfold Timed.Exact project at exactState ⊢
      simp only [Request.record, Request.slots]
      exact exactState
    · simp only [Request.record, Request.images, own, img]
    · intro accepted addr
      obtain ⟨_,done,auth⟩ := policy i own target accepted addr
      cases Option.some.inj (actual.symm.trans done)
      exact auth
  · intro separated
    have direct : ∀ q ∈ qs, q.frame.codeAt = q.frame.owner := by
      intro q mem
      obtain ⟨_,_,_,_,_,_,_,_,_,_,same,_,_,rfl⟩ := callPrefix fit played mem
      exact same
    obtain ⟨_,_,_,dom,image',ran,keys,result⟩ :=
      writer xs ⟨a,image,fit,qs,k,played,separated,direct⟩
    cases Option.some.inj (image.symm.trans image')
    cases Option.some.inj (played.symm.trans ran)
    exact ⟨dom,keys,result⟩

end FormalEVM.IR.Auto.Batch.JournalReplay
