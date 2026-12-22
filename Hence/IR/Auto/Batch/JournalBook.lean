import Hence.IR.Auto.AddressBook
import Hence.IR.Auto.Batch.JournalWhole

/-! The selected run exhibits one separated address set. For every checked
    set, the same journal covers the client, its writable ledger and every
    token book. No assumption about global slot injectivity is needed. -/
namespace Hence.IR.Auto.Batch.JournalReplay.Participants
open World World.Execution ServiceReplay ProjectReplay AddressBook
attribute [local irreducible] World.Execution.run Creation.run project Token.Cell.key Token.Cell.slot
set_option maxHeartbeats 600000

def infer (token : Address) (books : List Book) (qs : List RecordedCall) : List Nat :=
  let fs := visits qs
  let lp := (Leaf.Ledger.collect token fs).flatMap fun (x,y) => [x,y]
  (0 :: books.map (·.creator.val) ++ lp ++ fs.flatMap participants).eraseDups

def ready (who : List Nat) (books : List Book) : Bool :=
  Leaf.Ledger.separated (pairs who) && TokenPeers.separate (cells who) &&
    books.all fun b => who.contains b.creator.val

def inBook (who : List Nat) (token : Address) (books : List Book) (qs : List RecordedCall) : Bool :=
  (Leaf.Ledger.collect token (visits qs)).all (pairs who).contains &&
    books.all fun b => AddressBook.covers who b.token qs

/-- The same journal is shared with the other entry and receipt checks. -/
def tested (token : Address) (books : List Book) : Keys := fun qs =>
  let who := infer token books qs
  ledgerKeys [token] books qs && ready who books && inBook who token books qs

variable {scope σ : Type} {token : Address} {catalog : Catalogs} {initial : DSL.State}
  {p : Dynamic.TextSource scope} {accepts : ExceptionSet} {rejection : Rejects catalog accepts}
  {init rt : Bytes} {peers : Images} {txs : List Transaction} {roots : List Root}
  {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ} {encode : σ → List Nat}
  {inv : σ → Prop} {router : Bucket.Plan} {ds : List (DSL.Fixed.Endpoint σ)}
  {groups : List (IR.Auto.Coverage.Group σ)} {pre : σ → EVM.Storage.State → Prop}
  {books : List Book} {requests : List Request}

theorem ledger {dep : Option Deployment} (h : Eligible dep (tested token books) requests) :
    Eligible dep (ledgerKeys [token] books) requests := by
  obtain ⟨a,image,fit,qs,k,ran,checks,self⟩ := h
  exact ⟨a,image,fit,qs,k,ran,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1,self⟩

/-- After a retained handoff, no execution premise is needed. A key
    conflict in the prefix would contradict separation of the entire book. -/
theorem completes {dep : Option Deployment} {a : Deployment} {who : List Nat}
    {token : Address} {books : List Book} {key : Nat} {xs : List Request}
    (role : StableRole dep token key) (image : dep = some a) (valid : ready who books = true)
    (scope : setupScope (some a) token key xs = true)
    (covered : inBook who token books (inspect a.entry xs).1 = true) :
    direct a xs = true ∧ driveJournal a.entry xs = some (inspect a.entry xs) ∧
    (project (inspect a.entry xs).2 token).current key = a.client.target.val := by
  obtain ⟨b,inst,all⟩ := role
  cases Option.some.inj (inst.symm.trans image)
  cases xs with
  | nil => contradiction
  | cons i xs =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp scope
    have whole := all i xs first rest
    simp only [handoff,Bool.and_eq_true] at first
    have one := first.1.1.1.1
    have later := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).1).1
    constructor
    · change direct _ ([i] ++ xs) = true
      rw [direct,List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨one,later⟩
    · cases seen : inspect a.entry (i::xs) with
      | mk qs k =>
        rw [seen] at whole covered
        dsimp only at whole
        split at whole
        · exact whole
        · obtain ⟨x,hx,y,hy,eq,neq⟩ := whole
          have sep := PairScope.separate (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
          have inside := List.all_eq_true.mp (Bool.and_eq_true_iff.mp covered).1
          have same := sep (List.contains_iff_mem.mp (inside x hx))
            (List.contains_iff_mem.mp (inside y hy)) eq
          exact False.elim (neq (Prod.ext same.1 same.2))

def Certified (init rt : Bytes) (plan : Timed.Plan) (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (catalog : Catalogs) (initial : DSL.State)
    (p : Dynamic.TextSource scope) (accepts : ExceptionSet) (rejection : Rejects catalog accepts)
    (requests : List Request) : Prop :=
  let c := Timed.FixedNetwork.checks (Timed.FixedNetwork.spec init plan ctor encode inv router ds groups pre)
    trivial (fun _ _ => trivial)
  ∃ a item, deploy ((init,rt)::peers) txs roots = some a ∧
    a.network = item :: roots.map (peer a.entry) ∧
    ∃ trace last, driveJournal a.entry requests = some (trace,last) ∧
    let selected := infer token books trace
    ready selected books = true ∧ direct a requests = true ∧ inBook selected token books trace = true ∧
    ∀ who, ready who books = true →
    (∀ xs, setupScope (some a) token p.key xs = true →
      inBook who token books (inspect a.entry xs).1 = true →
      direct a xs = true ∧ driveJournal a.entry xs = some (inspect a.entry xs) ∧
      (project (inspect a.entry xs).2 token).current p.key = a.client.target.val) ∧
    ∀ xs qs k, direct a xs = true → driveJournal a.entry xs = some (qs,k) →
      inBook who token books qs = true →
    c.Projected [item] a.network a.entry xs qs k ∧
    (∀ b ∈ books, TokenPeers.AccountedOn (cells who) b.token b.creator a.entry qs k) ∧
    ∃ d : Leaf.Ledger.Domain, d.keys = pairs who ∧
      (catalog d).profile.spec = p.program.runtime ∧
      let l := Leaf.Ledger.peerWithMiss (catalog d) token () (rejection d)
      ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t

theorem certify
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (origins : BooksFromActivation init rt peers txs books)
    (family : AuthoredOn (deploy ((init,rt)::peers) txs roots) token catalog initial p accepts rejection)
    (role : StableRole (deploy ((init,rt)::peers) txs roots) token p.key)
    (checked : (deploy ((init,rt)::peers) txs roots).any (fun a => complete a requests) = true)
    (accepted : Eligible (deploy ((init,rt)::peers) txs roots) (tested token books) requests) :
    Certified init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection requests := by
  obtain ⟨a,image,_,trace,last,ran,checks,_⟩ := accepted
  rw [image,Option.any_some] at checked
  obtain ⟨d,s,fee,found,created,all⟩ := network
  refine ⟨a,client d init rt s fee,image,?_⟩
  have deployed := image
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  simp only [tested,Bool.and_eq_true] at checks
  obtain ⟨⟨_,valid⟩,sample⟩ := checks
  refine ⟨rfl,trace,last,ran,valid,(Bool.and_eq_true_iff.mp checked).1,sample,?_⟩
  intro who separated
  refine ⟨fun _ => completes role image separated,?_⟩
  intro xs qs k inputs played access
  obtain ⟨_,_,exec,fit,self,_⟩ := automaticOfRun (providers := [token]) (books := [])
    image played (direct.iff.mp inputs)
  cases Option.some.inj (exec.symm.trans played)
  obtain ⟨_,_,run,_,_,_,projected⟩ := (all {}).2 xs fit
  cases Option.some.inj (played.symm.trans run)
  simp only [inBook,ready,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at access separated
  refine ⟨projected,?_,⟨_,separated.1.1⟩,rfl,family _ image xs qs k inputs fit played self _ (fun _ h => access.1 _ h)⟩
  intro b m
  exact TokenPeers.fromOriginOn ((origins _ found s {}).1 b m) played self
    (TokenPeers.separate.sound separated.1.2) (List.mem_append_left _ (List.mem_map_of_mem (separated.2 b m)))
    (AddressBook.covers.iff.mp (access.2 b m))

end Hence.IR.Auto.Batch.JournalReplay.Participants
