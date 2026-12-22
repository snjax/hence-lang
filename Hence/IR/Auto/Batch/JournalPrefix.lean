import Hence.IR.Auto.Batch.JournalExtension

/-! Automatically follow one provider model across a whole mixed journal,
    including dynamic entry points. The prefix is computed from requests.
    Key separation, failure and supported execution are outputs of the check. -/
namespace Hence.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay ProjectReplay
attribute [local irreducible] World.Execution.run Creation.run Token.Cell.key Token.Cell.slot

variable {scope : Type} {token : Address} {catalog : Catalogs} {initial : DSL.State}
  {p : Dynamic.TextSource scope} {accepts : ExceptionSet}
  {init rt : Bytes} {peers : Images} {txs : List Transaction} {roots : List Root}

def AuthoredHistory (token : Address) (catalog : Catalogs) (initial : DSL.State)
    (p : Dynamic.TextSource scope) (accepts : ExceptionSet) (rejection : Rejects catalog accepts)
    (qs : List RecordedCall) (k : State) : Prop :=
    let keys := Leaf.Ledger.collect token (visits qs)
    if Leaf.Ledger.separated keys then
      ∃ d : Leaf.Ledger.Domain, d.keys = keys ∧ (catalog d).profile.spec = p.program.runtime ∧
        let l := Leaf.Ledger.peerWithMiss (catalog d) token () (rejection d)
        ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t
    else ∃ x ∈ keys, ∃ y ∈ keys, LP.limit x.1 x.2 = LP.limit y.1 y.2 ∧ x ≠ y
def PrefixHistory (dep : Option Deployment) (token : Address) (catalog : Catalogs)
    (initial : DSL.State) (p : Dynamic.TextSource scope) (accepts : ExceptionSet)
    (rejection : Rejects catalog accepts) : Prop :=
  ∃ a, dep = some a ∧ ∀ xs, direct a xs = true →
    let (qs,k) := inspect a.entry xs
    complete a (xs.take qs.length) = true ∧ driveJournal a.entry (xs.take qs.length) = some (qs,k) ∧
    AuthoredHistory token catalog initial p accepts rejection qs k

/-- Reuse one peer proof for any separated domain covering every actual visit. -/
def AuthoredOn (dep : Option Deployment) (token : Address) (catalog : Catalogs)
    (initial : DSL.State) (p : Dynamic.TextSource scope) (accepts : ExceptionSet)
    (rejection : Rejects catalog accepts) : Prop :=
  ∀ a, dep = some a → ∀ xs qs k, direct a xs = true →
    ServiceRoots.Admits a.network (fun _ _ => True) Coverage.Ordinary a.entry xs →
    driveJournal a.entry xs = some (qs,k) →
    (∀ q ∈ qs, q.frame.codeAt = q.frame.owner) →
    ∀ d : Leaf.Ledger.Domain, Leaf.Ledger.collect token (visits qs) ⊆ d.keys →
      (catalog d).profile.spec = p.program.runtime ∧
        let l := Leaf.Ledger.peerWithMiss (catalog d) token () (rejection d)
        ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t

theorem authoredOn {layout : Dynamic.TextLayout} {price fee : Nat} {meter : Writer.Meter}
    (rejection : Rejects catalog accepts)
    (foreign : ForeignEntries (deploy ((init,rt)::peers) txs roots) token (Leaf.Ledger.headers catalog))
    (start : ∀ d, installed init rt peers txs token (catalog d) = true ∧
      Initialized init rt peers txs roots token (catalog d) [] () initial)
    (valid : Leaf.Ledger.validHeaders (Leaf.Ledger.headers catalog) = true)
    (entries : ∀ d, (catalog d).entries = Leaf.Ledger.headers catalog)
    (filter : ∀ d, (catalog d).permit = d.permit)
    (live : Leaf.Ledger.Domain → scope)
    (source : ∀ d, (catalog d).profile.spec = p.program.runtime)
    (repr : ∀ d a st, (catalog d).profile.repr () a st ↔ p.valid a ∧ p.rep (live d) st a)
    (cert : ∀ d, p.Complete layout (catalog d).profile.code accepts price fee meter) :
    AuthoredOn (deploy ((init,rt)::peers) txs roots) token catalog initial p accepts rejection := by
  intro a image xs qs k inputs fit ran self d covered
  have allowed (f : Frame) (mem : f ∈ visits qs) (own : f.owner = token)
      (hit : allows (Leaf.Ledger.headers catalog) f) : (catalog d).admits f = true := by
    obtain ⟨h,row,yes⟩ := hit
    unfold Leaf.Catalog.admits
    rw [entries d,filter d]
    exact List.any_eq_true.mpr ⟨h,row,Bool.and_eq_true_iff.mpr ⟨yes,
      Leaf.Ledger.Domain.permit_of_subset (d := d) covered (List.all_eq_true.mp valid h row) yes mem own⟩⟩
  refine ⟨source d,(authored (token := token) (rejection d) (live d) (repr d) (cert d)).link
    (fun _ _ => trivial) (readyPeer (start d) image) ran self ?_ ?_⟩
  · intro q m own outside
    by_cases hit : allows (Leaf.Ledger.headers catalog) q.frame
    · exact .inl (allowed _ (List.mem_flatMap.mpr ⟨q,m,.head _⟩) own hit)
    · exact .inr ⟨⟨outside,hit⟩,by rw [entries d]; exact hit⟩
  · intro q m other x reached own
    exact .inl (allowed _ (List.mem_flatMap.mpr ⟨q,m,.tail _ (List.mem_map.mpr ⟨x,reached,rfl⟩)⟩)
      own (foreign a image _ _ _ inputs fit ran q m other x reached own))

theorem prefixHistory {rejection : Rejects catalog accepts}
    (probe : Diagnosed (deploy ((init,rt)::peers) txs roots) token accepts p.key)
    (family : AuthoredOn (deploy ((init,rt)::peers) txs roots) token catalog initial p accepts rejection) :
    PrefixHistory (deploy ((init,rt)::peers) txs roots) token catalog initial p accepts rejection := by
  obtain ⟨a,image,all⟩ := probe
  refine ⟨a,image,?_⟩
  intro xs ok
  obtain ⟨qs,k,seen,good,ran,_⟩ := all xs ok
  rw [seen]
  refine ⟨good,ran,?_⟩
  unfold AuthoredHistory
  dsimp only
  split
  next sep =>
    let d : Leaf.Ledger.Domain := ⟨_,sep⟩
    have inputs := (Bool.and_eq_true_iff.mp good).1
    obtain ⟨_,_,exec,fit,self,_⟩ := automaticOfRun (providers := [token]) (books := [])
      image ran (direct.iff.mp inputs)
    cases Option.some.inj (exec.symm.trans ran)
    exact ⟨d,rfl,family a image _ qs k inputs fit ran self d (fun _ h => h)⟩
  next bad => exact PairScope.conflict (Bool.eq_false_iff.mpr bad)

variable {σ : Type} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {books : List Book}

/-- A single machine trace and a single final ledger for every component.
    Neither completion nor key separation is required to obtain this result.
    If the next frame is unsupported it is excluded from every projection. -/
def JointHistory (init rt : Bytes) (plan : Timed.Plan) (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (catalog : Catalogs) (initial : DSL.State)
    (p : Dynamic.TextSource scope) (accepts : ExceptionSet) (rejection : Rejects catalog accepts) : Prop :=
  let c := Timed.FixedNetwork.checks (Timed.FixedNetwork.spec init plan ctor encode inv router ds groups pre)
    trivial (fun _ _ => trivial)
  let d := deploy ((init,rt)::peers) txs roots
  ∃ a item, d = some a ∧ a.network = item :: roots.map (peer a.entry) ∧
    ∀ xs, direct a xs = true →
      let (qs,k) := inspect a.entry xs
      let ys := xs.take qs.length
      driveJournal a.entry ys = some (qs,k) ∧
      c.Projected [item] a.network a.entry ys qs k ∧
      (∀ b ∈ books, if TokenPeers.separate (TokenPeers.cells b.token b.creator [] qs)
        then TokenPeers.Accounted b.token b.creator a.entry qs k else TokenConflict b qs) ∧
      AuthoredHistory token catalog initial p accepts rejection qs k ∧
      (if ledgerKeys [token] books qs then Eligible d (ledgerKeys [token] books) ys
       else Collision [token] books qs) ∧
      (∀ i, xs[qs.length]? = some i → i.payable k →
        World.Execution.run (i.credit k) i.frame = none ∧
        i.frame.owner = token ∧ accepts (World.Pure.input i.frame) ∧
        (project (i.credit k) token).current p.key ≠ a.client.target.val ∧
        ∃ z g, Coverage.Descendant (i.credit k) i.frame z g ∧ Calls.precompile g.codeAt = true)

theorem jointHistory {rejection : Rejects catalog accepts}
    (network : Explained init rt plan ctor encode inv router ds groups pre peers txs roots [token] books complete)
    (probe : Diagnosed (deploy ((init,rt)::peers) txs roots) token accepts p.key)
    (ledger : PrefixHistory (deploy ((init,rt)::peers) txs roots) token catalog initial p accepts rejection)
    (total : ExceptTotal (deploy ((init,rt)::peers) txs roots) token accepts) :
    JointHistory init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection := by
  obtain ⟨a,item,image,links,account⟩ := network
  obtain ⟨b,check,history⟩ := ledger
  obtain ⟨c,see,diagnose⟩ := probe
  cases Option.some.inj (image.symm.trans check)
  cases Option.some.inj (image.symm.trans see)
  refine ⟨a,item,image,links,?_⟩
  intro xs directInputs
  obtain ⟨qs,k,observed,good,ran,stop⟩ := diagnose xs directInputs
  have lp := history xs directInputs
  rw [observed] at lp ⊢
  obtain ⟨_,_,played,projected,tokens,keys⟩ := account _ good
  cases Option.some.inj (ran.symm.trans played)
  refine ⟨ran,projected,tokens,lp.2.2,keys,?_⟩
  intro i h paid
  have single : direct a [i] = true := direct.iff.mpr (by
    intro j m
    cases List.mem_singleton.mp m
    exact direct.iff.mp directInputs i (List.mem_of_getElem? h))
  obtain ⟨stuck,native,other⟩ := (stop i h).2 paid
  obtain ⟨own,hit⟩ := total a image _ qs k (Bool.and_eq_true_iff.mp good).1 ran i single stuck
  exact ⟨stuck,own,hit,other own hit,native⟩

end Hence.IR.Auto.Batch.JournalReplay
