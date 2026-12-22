import Hence.IR.Auto.Batch.ParticipantInputs
import Hence.IR.Auto.JournalBudget

/-! Admission independent of later receipts or storage keys. A retained
    ordinary handoff is checked on the activation ledger. Every subsequent
    request is checked on its envelope alone, including dynamic writer calls.
    Without handoff, exclude only exceptional provider requests and check
    every root on inputs alone, including the first. Both modes cover all
    finite lists over a chosen participant domain. -/
namespace Hence.IR.Auto.Batch.JournalReplay.Participants
open World World.Execution ServiceReplay ProjectReplay AddressBook
attribute [local irreducible] World.Execution.run Creation.run project Token.Cell.key Token.Cell.slot
set_option maxHeartbeats 600000

variable {scope σ : Type} {token : Address} {catalog : Catalogs} {initial : DSL.State}
  {p : Dynamic.TextSource scope} {accepts : ExceptionSet} {rejection : Rejects catalog accepts}
  {init rt code : Bytes} {peers : Images} {txs : List Transaction} {roots : List Root}
  {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ} {encode : σ → List Nat}
  {inv : σ → Prop} {router : Bucket.Plan} {ds : List (DSL.Fixed.Endpoint σ)}
  {groups : List (IR.Auto.Coverage.Group σ)} {pre : σ → EVM.Storage.State → Prop}
  {books : List Book} {field : σ → Nat} {roles : List (List DSL.Fixed.Header)} {codes : List Bytes}
  {who : List Nat} {a : Deployment} {xs : List Request} {key : Nat} {sig : DSL.Signature}

/-- The first request is checked on the initial state. All later tests are
    on top-level inputs. Reserve the full gas charge and value separately
    for each payer. A free frame consumes no reserve. -/
def admit (a : Deployment) (who : List Nat) (token : Address) (books : List Book)
    (key : Nat) (accepts : ExceptionSet) [DecidablePred accepts] : List Request → Bool
  | [] => false
  | i :: rest =>
    handoff a token key i && !decide (accepts (Pure.input i.frame)) &&
    direct a rest && rest.all (fun r => r.frame.owner != token || r.frame.sender != a.client.target) &&
    Budget.check a.entry (i::rest) &&
    preflight who token books (i::rest)

/-- With no required setup, the only excluded dispatch on a known site
    is the provider's exceptional entry. This never runs a request. -/
def admitOrdinary (a : Deployment) (who : List Nat) (token : Address) (books : List Book)
    (accepts : ExceptionSet) [DecidablePred accepts] (xs : List Request) : Bool :=
  direct a xs && xs.all (fun i => i.frame.owner != token || !decide (accepts (Pure.input i.frame))) &&
    Budget.check a.entry xs && preflight who token books xs

section Inputs
variable [DecidablePred accepts]

private theorem prefixOK {later : List Request} {i : Request}
    (ok : admit a who token books key accepts (xs ++ i :: later) = true) :
    (xs = [] ∧ ¬ accepts (Pure.input i.frame)) ∨ admit a who token books key accepts xs = true := by
  cases xs with
  | nil =>
    simp only [List.nil_append,admit,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at ok
    exact .inl ⟨rfl,ok.1.1.1.1.2⟩
  | cons j js =>
    right
    simp only [List.cons_append,admit,direct,preflight,List.all_cons,List.all_append,Bool.and_eq_true] at ok ⊢
    have funded := Budget.initial (xs := j::js) (ys := i::later) ok.1.2
    exact ⟨⟨⟨⟨ok.1.1.1.1,ok.1.1.1.2.1⟩,ok.1.1.2.1⟩,funded⟩,ok.2.1,ok.2.2.1⟩

/-- The observed-prefix test follows from the input-only reserve.
    No success or termination hypothesis is needed. -/
private theorem affordableOfBudget (inputs : direct a xs = true)
    (funded : Budget.check a.entry xs = true) : affordable a.entry xs = true := by
  apply Bool.or_eq_true_iff.mpr
  right
  generalize seen : inspect a.entry xs = pair
  obtain ⟨qs,k⟩ := pair
  obtain ⟨past,later,eq,ran,_⟩ := inspect.sound seen
  have len : qs.length = past.length := by
    simpa only [List.length_map] using congrArg List.length (ServiceRoots.journalOrder ran)
  subst xs
  dsimp only
  rw [len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  cases later with
  | nil => rfl
  | cons r rest =>
    exact decide_eq_true (Budget.payable funded
      (fun i m => (direct.iff.mp inputs i (List.mem_append_left _ m)).1) ran)

private theorem domainOf (scope : preflight who token books xs = true) :
    ∀ i ∈ xs, audience token books i.frame ⊆ who := by
  simp only [preflight,List.all_eq_true,List.contains_iff_mem] at scope
  exact fun r h _ m => scope r h _ m

private theorem prepare (ok : admit a who token books key accepts xs = true) :
    setupScope (some a) token key xs = true ∧ direct a xs = true ∧
    ∀ i ∈ xs, audience token books i.frame ⊆ who := by
  cases xs with
  | nil => contradiction
  | cons i rest =>
    simp only [admit,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨first,_⟩,later⟩,senders⟩,funded⟩,scope⟩ := ok
    have one : direct a [i] = true := by
      simp only [handoff,Bool.and_eq_true] at first
      exact first.1.1.1.1
    have inputs : direct a (i::rest) = true := by
      change direct a ([i] ++ rest) = true
      rw [direct,List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨one,later⟩
    refine ⟨Bool.and_eq_true_iff.mpr ⟨first,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨later,senders⟩,affordableOfBudget inputs funded⟩⟩,inputs,?_⟩
    exact domainOf scope
end Inputs

/-- Even an unsuccessful dynamic writer can reach at most the authorized
    getter. All ordinary provider entries have no children at all. -/
private def Provider (d : Option Deployment) (token : Address) (key : Nat) (sig : DSL.Signature)
    (accepts : ExceptionSet) :=
  ∀ a, d = some a → ∀ xs qs k,
    ServiceRoots.Admits a.network (fun _ _ => True) Coverage.Ordinary a.entry xs →
    driveJournal a.entry xs = some (qs,k) → ∀ i : Request,
    i.frame.owner = token → i.frame.codeAt = i.frame.owner →
    (¬ accepts (Pure.input i.frame) ∨ (project k token).current key = a.client.target.val) →
    ∀ o, World.Execution.run (i.credit k) i.frame = some o →
      ∀ x ∈ o.observed, x.frame.data = Dynamic.payload sig

private theorem provider
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (query : QueriesFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots
      token code (Dynamic.Policy accepts key sig field))
    (exposed : access init rt peers txs roots = true)
    (ordinary : ∀ f : Frame, f.owner = token → f.codeAt = f.owner → ¬ accepts (Pure.input f) →
      ∃ r ∈ roots, r.permits f) :
    Provider (deploy ((init,rt)::peers) txs roots) token key sig accepts := by
  obtain ⟨d,s,fee,found,made,policies⟩ := query
  obtain ⟨_,_,_,same,created,all⟩ := network
  cases Option.some.inj (found.symm.trans same)
  rw [made] at created
  cases created
  intro a image xs qs k fit played i own site valid o actual x mem
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,made] at image
  split at image <;> try contradiction
  split at image <;> try contradiction
  cases Option.some.inj image
  by_cases accepted : accepts (Pure.input i.frame)
  · obtain ⟨_,_,_,_,run,_,_,_,_,_,_,policy,_⟩ := policies {} xs fit
    cases Option.some.inj (played.symm.trans run)
    have bound : (project (i.credit k) i.frame.owner).current key = d.request.addr.val := by
      have pin := valid.resolve_left (fun h => h accepted)
      unfold project at pin ⊢
      rw [Request.slots,own]
      exact pin
    obtain ⟨_,done,auth⟩ := policy i own (site.trans own) accepted bound
    cases Option.some.inj (actual.symm.trans done)
    rcases auth with ⟨empty,_⟩ | ⟨_,_,_,one,_⟩
    · rw [empty] at mem
      contradiction
    rw [one] at mem
    cases List.mem_singleton.mp mem
    rfl
  · obtain ⟨_,_,run,_,images,_⟩ := (all {}).2 xs fit
    cases Option.some.inj (played.symm.trans run)
    have checked : publicRoles roots (i.credit k).ledger.code = true := by
      rw [Request.images,images]
      rw [access,found] at exposed
      exact exposed
    obtain ⟨_,done,empty⟩ := receiptOfPermitted checked (ordinary i.frame own site accepted)
    cases Option.some.inj (actual.symm.trans done)
    rw [empty] at mem
    contradiction

/-- Lift the top-level domain to all observed frames. A provider entry
    outside the ordinary dispatch must find the client in the control slot. -/
private theorem covered {d : Option Deployment}
    (frames : ParticipantFrames d token roles codes)
    (writer : Provider d token key sig accepts) (abi : abiOK roles sig = true)
    (image : d = some a) (all : direct a xs = true)
    (domain : ∀ i ∈ xs, audience token books i.frame ⊆ who)
    (authorized : ∀ before (i : Request) rest qs k, xs = before ++ i :: rest →
      driveJournal a.entry before = some (qs,k) → i.frame.owner = token →
      ¬ accepts (Pure.input i.frame) ∨ (project k token).current key = a.client.target.val) :
    inBook who token books (inspect a.entry xs).1 = true := by
  generalize seen : inspect a.entry xs = pair
  obtain ⟨qs,k⟩ := pair
  obtain ⟨past,later,splitPast,played,_⟩ := inspect.sound seen
  have prior : direct a past = true := by
    rw [splitPast,direct,List.all_append] at all
    exact (Bool.and_eq_true_iff.mp all).1
  have fit := ServiceRoots.Admits.of_run played (direct.iff.mp prior)
  refine ofParents (codes := codes) (images := a.entry.ledger.code) abi ?_ ?_ ?_
  · intro q h
    obtain ⟨_,i,_,_,_,_,eq,_,_,_,_,_,_,rfl⟩ := callPrefix fit played h
    apply domain i
    rw [splitPast,eq]
    exact List.mem_append_left _ (List.mem_append_right _ (.head _))
  · have foreign := frames a image xs all
    rw [seen] at foreign
    exact foreign
  · intro q h own
    obtain ⟨before,i,after,earlier,mid,o,eq,admitted,ran,_,site,_,actual,rfl⟩ :=
      callPrefix fit played h
    apply writer a image before earlier mid admitted ran i own site _ o actual
    have joined : xs = before ++ i :: (after ++ later) := by rw [splitPast,eq,List.append_assoc]; rfl
    exact authorized _ _ _ _ _ joined ran own

/-- Use strictly shorter actual prefixes when resolving a dynamic call.
    In particular, the ledger used to justify a query never includes the
    query's own receipt or its parent. No assumed state at any prefix. -/
private theorem carried {xs : List Request} [DecidablePred accepts] {d : Option Deployment}
    (role : StableRole d token key) (frames : ParticipantFrames d token roles codes)
    (writer : Provider d token key sig accepts) (abi : abiOK roles sig = true)
    (image : d = some a) (valid : ready who books = true)
    (ok : admit a who token books key accepts xs = true) :
    direct a xs = true ∧ driveJournal a.entry xs = some (inspect a.entry xs) ∧
    (project (inspect a.entry xs).2 token).current key = a.client.target.val ∧
    inBook who token books (inspect a.entry xs).1 = true := by
  obtain ⟨setup,all,domain⟩ := prepare ok
  have included := covered frames writer abi image all domain (by
    intro before i rest earlier mid joined ran _
    rcases prefixOK (show admit a who token books key accepts (before ++ i :: rest) = true
      from joined ▸ ok) with first | prefixAdmitted
    · exact .inl first.2
    have link := carried role frames writer abi image valid prefixAdmitted
    rw [inspect.ofRun ran] at link
    exact .inr link.2.2.1)
  obtain ⟨_,played,pin⟩ := completes role image valid setup included
  exact ⟨all,played,pin,included⟩
termination_by xs.length
decreasing_by rw [joined,List.length_append,List.length_cons]; omega

/-- Any obstruction to further execution contradicts either the budget
    or the dispatch check. The proof uses the maximal prefix internally. -/
private theorem ordinaryRun {d : Option Deployment} [DecidablePred accepts]
    (total : ExceptTotal d token accepts) (frames : ParticipantFrames d token roles codes)
    (writer : Provider d token key sig accepts) (abi : abiOK roles sig = true)
    (image : d = some a) (ok : admitOrdinary a who token books accepts xs = true) :
    direct a xs = true ∧ driveJournal a.entry xs = some (inspect a.entry xs) ∧
    inBook who token books (inspect a.entry xs).1 = true := by
  simp only [admitOrdinary,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨inputs,ordinary⟩,funded⟩,scope⟩ := ok
  have safe : ∀ i ∈ xs, i.frame.owner = token → ¬ accepts (Pure.input i.frame) := by
    intro i m own
    simpa [own] using List.all_eq_true.mp ordinary i m
  refine ⟨inputs,?_,covered frames writer abi image inputs (domainOf scope) ?_⟩
  · generalize seen : inspect a.entry xs = pair
    obtain ⟨qs,k⟩ := pair
    obtain ⟨past,later,splitPast,played,stop⟩ := inspect.sound seen
    subst xs
    cases later with
    | nil => simpa using played
    | cons i tail =>
      have m : i ∈ past ++ i :: tail := List.mem_append_right _ (.head _)
      have prior : direct a past = true := direct.iff.mpr
        (fun r h => direct.iff.mp inputs r (List.mem_append_left _ h))
      have single : direct a [i] = true := direct.iff.mpr (by
        intro r h
        cases List.mem_singleton.mp h
        exact direct.iff.mp inputs i m)
      have paid := Budget.payable funded (fun r h => (direct.iff.mp prior r h).1) played
      obtain ⟨own,hit⟩ := total _ image _ _ _ prior played i single (stop i tail rfl paid)
      exact absurd hit (safe i m own)
  · intro before i rest _ _ joined _ own
    exact .inl (safe i (joined.symm ▸ List.mem_append_right _ (.head _)) own)

/-- Only handoff mode fixes the issuer. Ordinary mode allows successful
    updates to addresses outside the modeled execution domain. -/
inductive Admission where
  | handoff
  | ordinary

def Admission.check (policy : Admission) (a : Deployment) (who : List Nat) (token : Address)
    (books : List Book) (key : Nat) (accepts : ExceptionSet) [DecidablePred accepts] :=
  match policy with
  | .handoff => admit a who token books key accepts
  | .ordinary => admitOrdinary a who token books accepts

def Admission.post (policy : Admission) (a : Deployment) (token : Address) (key : Nat) (k : State) :=
  match policy with
  | .handoff => (project k token).current key = a.client.target.val
  | .ordinary => True

/-- The user chooses the participants and checks the whole domain once.
    Every future series accepted by the input-only predicate has a complete
    joint history on this very domain. Success of a call is not required. -/
def Closed (init rt : Bytes) (plan : Timed.Plan) (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (catalog : Catalogs) (initial : DSL.State)
    (p : Dynamic.TextSource scope) (accepts : ExceptionSet) [DecidablePred accepts]
    (rejection : Rejects catalog accepts) (policy : Admission := .handoff) : Prop :=
  let c := Timed.FixedNetwork.checks (Timed.FixedNetwork.spec init plan ctor encode inv router ds groups pre)
    trivial (fun _ _ => trivial)
  ∃ a item, deploy ((init,rt)::peers) txs roots = some a ∧
    a.network = item :: roots.map (peer a.entry) ∧
    ∀ who, ready who books = true → ∀ xs, policy.check a who token books p.key accepts xs = true →
    ∃ qs k, driveJournal a.entry xs = some (qs,k) ∧ qs.length = xs.length ∧
      policy.post a token p.key k ∧ inBook who token books qs = true ∧
      c.Projected [item] a.network a.entry xs qs k ∧
      (∀ b ∈ books, TokenPeers.AccountedOn (cells who) b.token b.creator a.entry qs k) ∧
      ∃ d : Leaf.Ledger.Domain, d.keys = pairs who ∧
        (catalog d).profile.spec = p.program.runtime ∧
        let l := Leaf.Ledger.peerWithMiss (catalog d) token () (rejection d)
        ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t

section Close
variable [DecidablePred accepts]
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (origins : BooksFromActivation init rt peers txs books)
    (family : AuthoredOn (deploy ((init,rt)::peers) txs roots) token catalog initial p accepts rejection)
    (role : StableRole (deploy ((init,rt)::peers) txs roots) token p.key)
    (query : QueriesFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots
      token code (Dynamic.Policy accepts p.key p.owner field))
    (frames : ParticipantFrames (deploy ((init,rt)::peers) txs roots) token roles codes)
    (exposed : access init rt peers txs roots = true)
    (ordinary : ∀ f : Frame, f.owner = token → f.codeAt = f.owner → ¬ accepts (Pure.input f) →
      ∃ r ∈ roots, r.permits f)
    (abi : abiOK roles p.owner = true)

include network origins family role in
private theorem establish (policy : Admission)
    (checked : ∀ a, deploy ((init,rt)::peers) txs roots = some a → ∀ who, ready who books = true →
      ∀ xs, policy.check a who token books p.key accepts xs = true →
      direct a xs = true ∧ driveJournal a.entry xs = some (inspect a.entry xs) ∧
      policy.post a token p.key (inspect a.entry xs).2 ∧ inBook who token books (inspect a.entry xs).1 = true) :
    Closed init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection policy := by
  obtain ⟨a,image,_⟩ := id role
  obtain ⟨d,s,fee,found,created,all⟩ := network
  refine ⟨a,client d init rt s fee,image,?_⟩
  have deployed := image
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  refine ⟨rfl,?_⟩
  intro who valid xs admissible
  obtain ⟨inputs,played,pin,covered⟩ := checked _ image _ valid _ admissible
  generalize hx : inspect _ xs = pair at played pin covered
  obtain ⟨qs,k⟩ := pair
  have size := congrArg List.length (ServiceRoots.journalOrder played)
  simp only [List.length_map] at size
  refine ⟨_,_,played,size,pin,covered,?_⟩
  obtain ⟨_,_,exec,fit,self,_⟩ := automaticOfRun (providers := [token]) (books := [])
    image played (direct.iff.mp inputs)
  cases Option.some.inj (exec.symm.trans played)
  obtain ⟨_,_,run,_,_,_,projected⟩ := (all {}).2 xs fit
  cases Option.some.inj (played.symm.trans run)
  simp only [inBook,ready,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at covered valid
  refine ⟨projected,?_,⟨_,valid.1.1⟩,rfl,family _ image xs _ _ inputs fit played self _ (fun _ h => covered.1 _ h)⟩
  intro b m
  exact TokenPeers.fromOriginOn ((origins _ found s {}).1 b m) played self
    (TokenPeers.separate.sound valid.1.2) (List.mem_append_left _ (List.mem_map_of_mem (valid.2 b m)))
    (AddressBook.covers.iff.mp (covered.2 b m))

include network origins family role query frames exposed ordinary abi

theorem closed :
    Closed init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection :=
  establish network origins family role .handoff fun _ image _ valid _ =>
    carried role frames (provider network query exposed ordinary) abi image valid

theorem closedOrdinary (total : ExceptTotal (deploy ((init,rt)::peers) txs roots) token accepts) :
    Closed init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection .ordinary :=
  establish network origins family role .ordinary fun _ image _ _ _ ok => by
    obtain ⟨inputs,played,book⟩ := ordinaryRun total frames (provider network query exposed ordinary) abi image ok
    exact ⟨inputs,played,trivial,book⟩

end Close
end Hence.IR.Auto.Batch.JournalReplay.Participants
