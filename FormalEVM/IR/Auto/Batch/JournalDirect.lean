import FormalEVM.IR.Auto.Batch.JournalReplay
import FormalEVM.IR.Auto.Batch.ProjectDirect
import FormalEVM.IR.Auto.ServiceSeries

/-! Admission from constructor inputs and the top-level envelopes only.
    Any calldata is allowed at the client and at local peers. A tagged peer
    accepts its checked selectors. Key overlap has a separate, explicit
    counterexample on the reached frames, including discarded attempts. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof ProjectReplay
attribute [local irreducible] World.Execution.run Creation.run Token.Cell.key Token.Cell.slot

/-- No execution-dependent predicate. The allowed frame set comes from
    the mixed activation certificate. Keep, calldata length, gas and
    transaction openings are unconstrained. -/
def requests (roots : List Root) (client : Address) (xs : List Request) : Bool :=
  xs.all fun i => i.frame.value == 0 && i.fee.isNone && i.frame.codeAt == i.frame.owner &&
    (i.frame.owner == client || roots.any fun r =>
      i.frame.codeAt == r.addr && r.tags.all fun tags =>
        tags.contains (Region.sig (World.Pure.input i.frame)))

theorem requests.sound {roots : List Root} {client : Address} {xs : List Request}
    (ok : requests roots client xs = true) :
    ∀ i ∈ xs, i.free ∧ Allowed roots client i.frame := by
  simp only [requests,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Option.isNone_iff_eq_none,List.any_eq_true] at ok
  intro i mem
  obtain ⟨⟨free,same⟩,hit⟩ := ok i mem
  refine ⟨free,same,hit.imp_right ?_⟩
  rintro ⟨r,m,address,tag⟩
  refine ⟨r,m,address,.inl ⟨address,?_⟩⟩
  cases eq : r.tags <;> simp_all only [Option.all,List.contains_iff_mem]

theorem requests.complete {roots : List Root} {client : Address} {xs : List Request}
    (inputs : ∀ i ∈ xs, i.free ∧ i.frame.codeAt = i.frame.owner ∧
      (i.frame.owner = client ∨ ∃ r ∈ roots, r.admits i.frame)) :
    requests roots client xs = true := by
  simp only [requests,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Option.isNone_iff_eq_none,List.any_eq_true]
  intro i mem
  obtain ⟨free,same,hit⟩ := inputs i mem
  refine ⟨⟨free,same⟩,hit.imp_right ?_⟩
  rintro ⟨r,m,address,tag⟩
  refine ⟨r,m,address,?_⟩
  cases eq : r.tags <;> simp_all only [Option.all,List.contains_iff_mem]

def TokenConflict (book : Book) (qs : List RecordedCall) :=
  let ks := TokenPeers.cells book.token book.creator [] qs
  ∃ a ∈ ks, ∃ b ∈ ks, a.slot = b.slot ∧ a.key ≠ b.key

theorem tokenConflict {book : Book} {qs : List RecordedCall}
    (bad : TokenPeers.separate (TokenPeers.cells book.token book.creator [] qs) ≠ true) :
    TokenConflict book qs := by
  simp only [TokenPeers.separate,List.all_map,Function.comp_def] at bad
  obtain ⟨a,ma,bad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr bad)
  obtain ⟨b,mb,bad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr bad)
  simp only [decide_eq_true_eq,not_or] at bad
  exact ⟨a,ma,b,mb,Classical.byContradiction bad.2,bad.1⟩

/-- A collision requires distinct *logical* keys in one account. The same
    numeric slot at another address, or the same key twice, is harmless. -/
def Collision (providers : List Address) (books : List Book) (qs : List RecordedCall) :=
  (∃ addr ∈ providers,
    let ks := Leaf.Ledger.collect addr (visits qs)
    ∃ a ∈ ks, ∃ b ∈ ks, LP.limit a.1 a.2 = LP.limit b.1 b.2 ∧ a ≠ b) ∨
  ∃ book ∈ books, TokenConflict book qs

theorem collision {providers : List Address} {books : List Book} {qs : List RecordedCall}
    (bad : ledgerKeys providers books qs = false) : Collision providers books qs := by
  rcases Bool.and_eq_false_iff.mp bad with left|right
  · obtain ⟨addr,mem,bad⟩ := List.all_eq_false.mp left
    exact .inl ⟨addr,mem,PairScope.conflict (Bool.eq_false_iff.mpr bad)⟩
  · obtain ⟨book,mem,bad⟩ := List.all_eq_false.mp right
    exact .inr ⟨book,mem,tokenConflict bad⟩

theorem Eligible.installed {d : Option Deployment} {keys : Keys} {xs : List Request}
    (eligible : Eligible d keys xs) : d.isSome = true := by
  obtain ⟨_,rfl,_⟩ := eligible
  rfl

abbrev Admission := Deployment → List Request → Bool

def tagged (roots : List Root) (a : Deployment) := requests roots a.client.target

/-- The input predicate guarantees actual execution. Even if a collision is
    found the machine journal and root admission remain valid. -/
def Automatic (d : Option Deployment) (roots : List Root)
    (providers : List Address) (books : List Book) (allow : Admission := tagged roots) : Prop :=
  ∃ a, d = some a ∧ ∀ xs, allow a xs = true →
    ∃ qs k, driveJournal a.entry xs = some (qs,k) ∧
      ServiceRoots.Admits a.network (fun _ _ => True) Coverage.Ordinary a.entry xs ∧
      (∀ q ∈ qs, q.frame.codeAt = q.frame.owner) ∧
      if ledgerKeys providers books qs then Eligible d (ledgerKeys providers books) xs
      else Collision providers books qs

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {codes : List Bytes} {P : FrameProof.Remote.EffectLaw}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {providers : List Address} {books : List Book}

/-- Reuse checked constructor execution and installed roles without
    evaluating deployment or a demonstration journal a second time. -/
theorem installedOfNetwork
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (createdFirst : creationPrefix txs = true) :
    (deploy ((init,rt)::peers) txs roots).isSome = true := by
  obtain ⟨d,s,fee,found,created,all⟩ := network
  let j := Creation.activate d.request.addr rt s d.peers {}
  have valid : roots.any (fun r => j.ledger.code r.addr != r.code) = false := by
    apply List.any_eq_false.mpr
    intro r m
    have link : j.ledger.code r.addr = r.code :=
      (all {}).1 (peer j r) (.tail _ (List.mem_map.mpr ⟨r,m,rfl⟩))
    simp [link]
  unfold j at valid
  simp only [deploy,createdFirst,bind,Option.bind,pure,Pure.pure,found,created,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,bne_self_eq_false,Bool.false_or,valid,Option.isSome_some]

theorem automaticOfRun {d : Option Deployment} {a : Deployment}
    {xs : List Request} {qs : List RecordedCall} {k : State}
    (image : d = some a) (ran : driveJournal a.entry xs = some (qs,k))
    (sites : ∀ i ∈ xs, i.frame.codeAt = i.frame.owner ∧ i.frame.owner ∈ Bundle.sites a.network) :
    ∃ qs k, driveJournal a.entry xs = some (qs,k) ∧
      ServiceRoots.Admits a.network (fun _ _ => True) Coverage.Ordinary a.entry xs ∧
      (∀ q ∈ qs, q.frame.codeAt = q.frame.owner) ∧
      if ledgerKeys providers books qs then Eligible d (ledgerKeys providers books) xs
      else Collision providers books qs := by
  have admit := ServiceRoots.Admits.of_run ran sites
  have direct (q : RecordedCall) (mem : q ∈ qs) : q.frame.codeAt = q.frame.owner := by
    have inside :
      (q.frame,q.keep) ∈ qs.map (fun v => (v.frame,v.keep)) := List.mem_map.mpr ⟨q,mem,rfl⟩
    rw [ServiceRoots.journalOrder ran] at inside
    obtain ⟨i,m,eq⟩ := List.mem_map.mp inside
    rw [← show i.frame = q.frame from congrArg Prod.fst eq]
    exact (sites i m).1
  refine ⟨qs,k,ran,admit,direct,?_⟩
  split
  next good => exact ⟨_,image,admit,qs,k,ran,good,direct⟩
  next bad => exact collision (Bool.eq_false_iff.mpr bad)

def SoundInputs (roots : List Root) (allow : Admission) : Prop :=
  ∀ a xs, allow a xs = true → ∀ i ∈ xs, i.free ∧ Allowed roots a.client.target i.frame

theorem automaticFor {allow : Admission}
    (sound : SoundInputs roots allow)
    (mixed : MixedFromActivation init rt plan ctor encode inv router ds groups pre targets codes P peers txs roots)
    (installed : (deploy ((init,rt)::peers) txs roots).isSome = true) :
    Automatic (deploy ((init,rt)::peers) txs roots) roots providers books allow := by
  obtain ⟨d,s,fee,_,found,created,_,_,all⟩ := mixed
  obtain ⟨a,deployed⟩ := Option.isSome_iff_exists.mp installed
  refine ⟨a,deployed,?_⟩
  have image := deployed
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  let entry := Creation.activate d.request.addr rt s d.peers {}
  have total : TotalSeries (Allowed roots d.request.addr) entry := by
    intro calls fit
    obtain ⟨rs,k,_,ran,_⟩ := all {} calls fit
    exact ⟨rs,k,ran,by simp⟩
  intro xs ok
  have inputs := sound _ _ ok
  obtain ⟨qs,k,ran,_⟩ := total.journal inputs
  have sites (i : Request) (m : i ∈ xs) : i.frame.codeAt = i.frame.owner ∧
      i.frame.owner ∈ Bundle.sites (client d init rt s fee :: roots.map (peer entry)) := by
    obtain ⟨_,same,hit⟩ := inputs i m
    refine ⟨same,?_⟩
    rcases hit with owner|⟨r,inside,address,_⟩
    · rw [owner]; exact .head _
    · rw [← same,address]
      exact .tail _ (List.mem_map.mpr ⟨peer entry r,List.mem_map.mpr ⟨r,inside,rfl⟩,rfl⟩)
  exact automaticOfRun image ran sites

theorem automatic
    (mixed : MixedFromActivation init rt plan ctor encode inv router ds groups pre targets codes P peers txs roots)
    (installed : (deploy ((init,rt)::peers) txs roots).isSome = true) :
    Automatic (deploy ((init,rt)::peers) txs roots) roots providers books :=
  automaticFor (fun _ _ => requests.sound) mixed installed

/-- A collision cannot invalidate the client's DSL execution theorem or
    another token's accounting. Link all checks to the same actual journal. -/
def Explained (init rt : Bytes) (plan : Timed.Plan) (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (providers : List Address) (books : List Book) (allow : Admission := tagged roots) : Prop :=
  let c := Timed.FixedNetwork.checks (Timed.FixedNetwork.spec init plan ctor encode inv router ds groups pre)
    trivial (fun _ _ => trivial)
  let d := deploy ((init,rt)::peers) txs roots
  ∃ a item, d = some a ∧ a.network = item :: roots.map (peer a.entry) ∧
    ∀ xs, allow a xs = true →
    ∃ qs k, driveJournal a.entry xs = some (qs,k) ∧
      c.Projected [item] a.network a.entry xs qs k ∧
      (∀ b ∈ books, if TokenPeers.separate (TokenPeers.cells b.token b.creator [] qs)
        then TokenPeers.Accounted b.token b.creator a.entry qs k else TokenConflict b qs) ∧
      if ledgerKeys providers books qs then Eligible d (ledgerKeys providers books) xs
      else Collision providers books qs

theorem Automatic.explain {allow : Admission}
    (h : Automatic (deploy ((init,rt)::peers) txs roots) roots providers books allow)
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (origins : BooksFromActivation init rt peers txs books) :
    Explained init rt plan ctor encode inv router ds groups pre peers txs roots providers books allow := by
  obtain ⟨a,deployed,admitted⟩ := h
  obtain ⟨d,s,fee,found,created,all⟩ := network
  refine ⟨a,client d init rt s fee,deployed,?_⟩
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  refine ⟨rfl,?_⟩
  intro xs ok
  obtain ⟨qs,k,played,admit,direct,keys⟩ := admitted xs ok
  obtain ⟨_,_,run,_,_,_,projected⟩ := (all {}).2 xs admit
  cases Option.some.inj (played.symm.trans run)
  refine ⟨_,_,played,projected,?_,keys⟩
  intro b mem
  split
  next good => exact (origins _ found s {}).2 xs qs k played direct b mem (TokenPeers.separate.sound good)
  next bad => exact tokenConflict bad

end FormalEVM.IR.Auto.Batch.JournalReplay
