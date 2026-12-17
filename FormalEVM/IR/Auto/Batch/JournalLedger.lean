import FormalEVM.IR.Auto.Batch.JournalDispatch

/-! A catalogued ledger has no remaining input condition on observed frames.
    Its own key collisions are reported independently of any other token. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay ProjectReplay FrameProof

def Rejects (catalog : Catalogs) (excluded : ExceptionSet) :=
  ∀ d, Leaf.Ledger.Rejects (catalog d).profile.code (missed excluded (Leaf.Ledger.headers catalog))

def Accounted (token : Address) (catalog : Catalogs) (initial : DSL.State)
    (excluded : ExceptionSet) (rejection : Rejects catalog excluded)
    (qs : List RecordedCall) (k : State) : Prop :=
  let keys := Leaf.Ledger.collect token (visits qs)
  if Leaf.Ledger.separated keys then
    ∃ d : Leaf.Ledger.Domain, d.keys = keys ∧
      ServiceReplay.Linked (Leaf.Ledger.peerWithMiss (catalog d) token () (rejection d)) initial qs k
  else ∃ a ∈ keys, ∃ b ∈ keys, LP.limit a.1 a.2 = LP.limit b.1 b.2 ∧ a ≠ b

/-- Joint history of a client, its ledger and all coins. The only input
    predicate concerns direct requests. A second, computed result for each
    account either links the actual execution or exhibits distinct colliding
    keys. No collision assumption is imposed on the client's history. -/
def LocalHistory {σ : Type} (init rt : Bytes) (plan : Timed.Plan) (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (catalog : Catalogs) (initial : DSL.State)
    (excluded : ExceptionSet) [DecidablePred excluded] (rejection : Rejects catalog excluded) : Prop :=
  let c := Timed.FixedNetwork.checks (Timed.FixedNetwork.spec init plan ctor encode inv router ds groups pre)
    trivial (fun _ _ => trivial)
  let d := deploy ((init,rt)::peers) txs roots
  ∃ a item, d = some a ∧ a.network = item :: roots.map (peer a.entry) ∧
    ∀ xs, requestsExcept roots token excluded a xs = true →
    ∃ qs k, driveJournal a.entry xs = some (qs,k) ∧
      c.Projected [item] a.network a.entry xs qs k ∧
      (∀ b ∈ books, if TokenPeers.separate (TokenPeers.cells b.token b.creator [] qs)
        then TokenPeers.Accounted b.token b.creator a.entry qs k else TokenConflict b qs) ∧
      Accounted token catalog initial excluded rejection qs k

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {peers : Images} {txs : List Transaction}
    {roots : List Root} {books : List Book} {token : Address} {catalog : Catalogs} {initial : DSL.State}

theorem localHistory {excluded : ExceptionSet} [DecidablePred excluded]
    (rejection : Rejects catalog excluded)
    (direct : Automatic (deploy ((init,rt)::peers) txs roots) roots [token] books
      (requestsExcept roots token excluded))
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (origins : BooksFromActivation init rt peers txs books)
    (closed : Within (deploy ((init,rt)::peers) txs roots) token (Leaf.Ledger.headers catalog)
      (requestsExcept roots token excluded) (missed excluded (Leaf.Ledger.headers catalog)))
    (start : ∀ d, installed init rt peers txs token (catalog d) = true ∧
      Initialized init rt peers txs roots token (catalog d) [] () initial)
    (valid : Leaf.Ledger.validHeaders (Leaf.Ledger.headers catalog) = true)
    (entries : ∀ d, (catalog d).entries = Leaf.Ledger.headers catalog)
    (filter : ∀ d, (catalog d).permit = d.permit) :
    LocalHistory init rt plan ctor encode inv router ds groups pre peers txs roots token books catalog initial
      excluded rejection := by
  obtain ⟨a,item,image,net,all⟩ := direct.explain network origins
  refine ⟨a,item,image,net,?_⟩
  intro xs ok
  obtain ⟨qs,k,ran,projected,coins,_⟩ := all xs ok
  refine ⟨qs,k,ran,projected,coins,?_⟩
  simp only [Accounted]
  split
  next good =>
    obtain ⟨other,created,admit⟩ := direct
    cases Option.some.inj (created.symm.trans image)
    obtain ⟨_,_,exec,_,self,_⟩ := admit xs ok
    cases Option.some.inj (exec.symm.trans ran)
    let dom : Leaf.Ledger.Domain := ⟨_,good⟩
    exact ⟨dom,rfl,Leaf.Ledger.linkWithMiss (d := dom) (c := catalog dom) (token := token)
      (live := ()) (rejection dom) (readyPeer (start dom) image) ran self valid
      (entries dom) (filter dom) rfl (closed a image xs ok qs k ran)⟩
  next bad => exact PairScope.conflict (Bool.eq_false_iff.mpr bad)

/-- Compile one role certificate, one dispatcher certificate and static
    header checks into a joint history, with no supplied execution. -/
theorem certifyHistory {excluded : ExceptionSet} [DecidablePred excluded] {tags : List Nat}
    {scope : Type} {c : Leaf.Catalog scope}
    (mixed : MixedFromActivation init rt plan ctor encode inv router ds groups pre targets codes
      (localABI c.profile.code (Leaf.Ledger.headers catalog)) peers txs roots)
    (present : installed init rt peers txs token c = true)
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (origins : BooksFromActivation init rt peers txs books)
    (created : (deploy ((init,rt)::peers) txs roots).isSome = true)
    (start : ∀ d, installed init rt peers txs token (catalog d) = true ∧
      Initialized init rt peers txs roots token (catalog d) [] () initial)
    (registered : (⟨token,c.profile.code,some tags⟩ : Root) ∈ roots)
    (mapped : (Leaf.Ledger.headers catalog).all (fun h => tags.contains (EVM.methodID h.canonical)) = true)
    (reject : Leaf.Ledger.Rejects c.profile.code (missed excluded (Leaf.Ledger.headers catalog)))
    (family : ∀ d, (catalog d).profile.code = c.profile.code)
    (valid : Leaf.Ledger.validHeaders (Leaf.Ledger.headers catalog) = true)
    (entries : ∀ d, (catalog d).entries = Leaf.Ledger.headers catalog)
    (filter : ∀ d, (catalog d).permit = d.permit) :
    LocalHistory init rt plan ctor encode inv router ds groups pre peers txs roots token books catalog initial
      excluded (fun d => (family d).symm ▸ reject) := by
  have sound := requestsExcept.sound registered mapped reject
  exact localHistory _ (automaticFor sound mixed created) network origins
    (JournalReplay.within sound requestsExcept.admit mixed present) start valid entries filter

end FormalEVM.IR.Auto.Batch.JournalReplay
