import FormalEVM.IR.Auto.Batch.JournalABI
import FormalEVM.IR.Auto.Batch.LedgerClosure

/-! A catalogued ledger has no remaining input condition on observed frames.
    Its own key collisions are reported independently of any other token. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay ProjectReplay FrameProof

def Accounted (token : Address) (catalog : Catalogs) (initial : DSL.State)
    (qs : List RecordedCall) (k : State) : Prop :=
  let keys := Leaf.Ledger.collect token (visits qs)
  if Leaf.Ledger.separated keys then
    ∃ d : Leaf.Ledger.Domain, d.keys = keys ∧ ServiceReplay.Linked ((catalog d).peer token ()) initial qs k
  else ∃ a ∈ keys, ∃ b ∈ keys, LP.limit a.1 a.2 = LP.limit b.1 b.2 ∧ a ≠ b

/-- Joint history of a client, its ledger and all coins. The only input
    predicate concerns direct requests. A second, computed result for each
    account either links the actual execution or exhibits distinct colliding
    keys. No collision assumption is imposed on the client's history. -/
def LocalHistory {σ : Type} (init rt : Bytes) (plan : Timed.Plan) (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (catalog : Catalogs) (initial : DSL.State) : Prop :=
  let c := Timed.FixedNetwork.checks (Timed.FixedNetwork.spec init plan ctor encode inv router ds groups pre)
    trivial (fun _ _ => trivial)
  let d := deploy ((init,rt)::peers) txs roots
  ∃ a item, d = some a ∧ a.network = item :: roots.map (peer a.entry) ∧
    ∀ xs, requestsWithABI roots token (Leaf.Ledger.headers catalog) a xs = true →
    ∃ qs k, driveJournal a.entry xs = some (qs,k) ∧
      c.Projected [item] a.network a.entry xs qs k ∧
      (∀ b ∈ books, if TokenPeers.separate (TokenPeers.cells b.token b.creator [] qs)
        then TokenPeers.Accounted b.token b.creator a.entry qs k else TokenConflict b qs) ∧
      Accounted token catalog initial qs k

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {peers : Images} {txs : List Transaction}
    {roots : List Root} {books : List Book} {token : Address} {catalog : Catalogs} {initial : DSL.State}

theorem localHistory
    (direct : Automatic (deploy ((init,rt)::peers) txs roots) roots [token] books)
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (origins : BooksFromActivation init rt peers txs books)
    (closed : Within (deploy ((init,rt)::peers) txs roots) roots token (Leaf.Ledger.headers catalog))
    (start : ∀ d, installed init rt peers txs token (catalog d) = true ∧
      Initialized init rt peers txs roots token (catalog d) [] () initial)
    (valid : Leaf.Ledger.validHeaders (Leaf.Ledger.headers catalog) = true)
    (entries : ∀ d, (catalog d).entries = Leaf.Ledger.headers catalog)
    (filter : ∀ d, (catalog d).permit = d.permit) :
    LocalHistory init rt plan ctor encode inv router ds groups pre peers txs roots token books catalog initial := by
  obtain ⟨a,item,image,net,all⟩ := direct.explain network origins
  refine ⟨a,item,image,net,?_⟩
  intro xs ok
  have accepted := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨qs,k,ran,projected,coins,_⟩ := all xs accepted
  refine ⟨qs,k,ran,projected,coins,?_⟩
  simp only [Accounted]
  split
  next good =>
    obtain ⟨other,created,admit⟩ := direct
    cases Option.some.inj (created.symm.trans image)
    obtain ⟨_,_,exec,admitted,self,_⟩ := admit xs accepted
    cases Option.some.inj (exec.symm.trans ran)
    have eligible : Eligible (deploy ((init,rt)::peers) txs roots) (ledgerKeys [token] []) xs :=
      ⟨_,image,admitted,qs,k,ran,by simpa [ledgerKeys] using good,self⟩
    obtain ⟨_,_,_,dom,create,played,keys,link⟩ := catalogued start xs eligible
    cases Option.some.inj (create.symm.trans image)
    cases Option.some.inj (played.symm.trans ran)
    exact ⟨dom,keys,link (Leaf.Ledger.covers_of_entries valid (entries dom)
      (filter dom) keys (closed a image xs ok qs k ran))⟩
  next bad => exact PairScope.conflict (Bool.eq_false_iff.mpr bad)

end FormalEVM.IR.Auto.Batch.JournalReplay
