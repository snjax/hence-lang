import FormalEVM.IR.Auto.Batch.JournalHandoff

/-! Composition rule for a role held by the client. Admissibility of the
    suffix also accounts for prior gas settlements when requests are priced. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay ProjectReplay
attribute [local irreducible] World.Execution.run Creation.run project
set_option maxHeartbeats 500000

variable {scope σ : Type} {token : Address} {catalog : Catalogs} {initial : DSL.State}
  {p : Dynamic.TextSource scope} {accepts : ExceptionSet} {rejection : Rejects catalog accepts}
  {init rt : Bytes} {peers : Images} {txs : List Transaction} {roots : List Root}
  {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ} {encode : σ → List Nat}
  {inv : σ → Prop} {router : Bucket.Plan} {ds : List (DSL.Fixed.Endpoint σ)}
  {groups : List (IR.Auto.Coverage.Group σ)} {pre : σ → EVM.Storage.State → Prop}
  {books : List Book}

/-- Frame-only zero-value suffixes require no additional execution. No claim is made on an empty series. -/
def setupScope (d : Option Deployment) (token : Address) (key : Nat) : List Request → Bool
  | [] => false
  | i :: xs => d.any fun a => handoff a token key i && afterHandoff a token i xs

/-- One execution of all requests, including the retained setup. Every
    component sees the same calls and final ledger. If storage separation
    fails, identify the two distinct keys in the reached frames. -/
def AfterSetup (init rt : Bytes) (plan : Timed.Plan) (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (DSL.Fixed.Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : Address) (books : List Book) (catalog : Catalogs) (initial : DSL.State)
    (p : Dynamic.TextSource scope) (accepts : ExceptionSet) (rejection : Rejects catalog accepts) : Prop :=
  let c := Timed.FixedNetwork.checks (Timed.FixedNetwork.spec init plan ctor encode inv router ds groups pre)
    trivial (fun _ _ => trivial)
  ∃ a item, deploy ((init,rt)::peers) txs roots = some a ∧
    a.network = item :: roots.map (peer a.entry) ∧
    ∀ requests, setupScope (some a) token p.key requests = true →
      let (qs,k) := inspect a.entry requests
      if ledgerKeys [token] books qs then
        driveJournal a.entry requests = some (qs,k) ∧ qs.length = requests.length ∧
        (project k token).current p.key = a.client.target.val ∧
        c.Projected [item] a.network a.entry requests qs k ∧
        (∀ b ∈ books, TokenPeers.Accounted b.token b.creator a.entry qs k) ∧
        ∃ d : Leaf.Ledger.Domain, d.keys = Leaf.Ledger.collect token (visits qs) ∧
          (catalog d).profile.spec = p.program.runtime ∧
          let l := Leaf.Ledger.peerWithMiss (catalog d) token () (rejection d)
          ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t
      else Collision [token] books qs

theorem afterSetup
    (all : JointHistory init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection)
    (stable : StableRole (deploy ((init,rt)::peers) txs roots) token p.key) :
    AfterSetup init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection := by
  obtain ⟨a,item,created,links,runAll⟩ := all
  obtain ⟨b,deployed,held⟩ := stable
  cases Option.some.inj (deployed.symm.trans created)
  refine ⟨a,item,created,links,?_⟩
  rintro (_|⟨i,xs⟩) admitted
  · contradiction
  obtain ⟨start,rest⟩ := Bool.and_eq_true_iff.mp admitted
  have role := held i xs start rest
  have directOne := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp start).1).1).1).1
  have mixed := runAll (i::xs) (by
    rw [show i::xs = [i] ++ xs from rfl]
    exact (show direct a ([i] ++ xs) = true from by
      unfold direct
      rw [List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨directOne,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).1).1⟩))
  cases obs : inspect a.entry (i::xs) with
  | mk qs k =>
    rw [obs] at role mixed
    dsimp only at role mixed ⊢
    split
    next ok =>
      have tests := Bool.and_eq_true_iff.mp ok
      have sep := List.all_eq_true.mp tests.1 token (.head _)
      rw [ite_eq_left sep] at role
      obtain ⟨played,pinned⟩ := role
      have size : qs.length = (i::xs).length := by
        simpa only [List.length_map] using congrArg List.length (ServiceRoots.journalOrder played)
      obtain ⟨_,view,coins,lp,_⟩ := mixed
      rw [size,List.take_length] at view
      refine ⟨played,size,pinned,view,fun b m => ?_,?_⟩
      · have one := coins b m
        rw [ite_eq_left (List.all_eq_true.mp tests.2 b m)] at one
        exact one
      · unfold AuthoredHistory at lp
        dsimp only at lp
        rw [ite_eq_left sep] at lp
        exact lp
    next bad => exact collision (Bool.eq_false_iff.mpr bad)


/-- When a checked journal exists, inspection returns exactly that journal. -/
theorem inspect.ofRun {j k : State} {xs : List Request} {qs : List RecordedCall}
    (played : driveJournal j xs = some (qs,k)) : inspect j xs = (qs,k) := by
  induction xs generalizing j qs with
  | nil =>
    simp only [driveJournal,Option.some.injEq,Prod.mk.injEq] at played
    rw [← played.1,← played.2,inspect]
  | cons i xs ih =>
    rw [driveJournal] at played
    rw [inspect]
    split at played
    · contradiction
    next paid =>
      rw [ite_eq_right paid]
      cases h : World.Execution.run (i.credit j) i.frame with
      | none => simp [h] at played
      | some o =>
        cases w : driveJournal (i.settle j o) xs with
        | none => simp [h,w] at played
        | some pair =>
          obtain ⟨rs,t⟩ := pair
          simp [h,w] at played
          obtain ⟨rfl,rfl⟩ := played
          simp only [ih w]

/-- A delivered journal has a complete simultaneous model even when no
    role was assigned. No separation or execution premise on the consumer. -/
def SelectedNetwork (init rt : Bytes) (plan : Timed.Plan) (ctor : DSL.Fixed.Constructor σ)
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
    ∃ qs k,
    driveJournal a.entry requests = some (qs,k) ∧ qs.length = requests.length ∧
    c.Projected [item] a.network a.entry requests qs k ∧
    (∀ b ∈ books, TokenPeers.Accounted b.token b.creator a.entry qs k) ∧
    ∃ d : Leaf.Ledger.Domain, d.keys = Leaf.Ledger.collect token (visits qs) ∧
      (catalog d).profile.spec = p.program.runtime ∧
      let l := Leaf.Ledger.peerWithMiss (catalog d) token () (rejection d)
      ∃ t, Extended l accepts (Authored p) initial qs t ∧ l.ready k t

theorem selectedNetwork {requests : List Request}
    (all : JointHistory init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection)
    (checked : (deploy ((init,rt)::peers) txs roots).any (fun a => complete a requests) = true)
    (accepted : Eligible (deploy ((init,rt)::peers) txs roots) (ledgerKeys [token] books) requests) :
    SelectedNetwork init rt plan ctor encode inv router ds groups pre peers txs roots token books
      catalog initial p accepts rejection requests := by
  obtain ⟨a,item,created,links,account⟩ := all
  obtain ⟨b,deployed,_,qs,k,ran,ok,_⟩ := accepted
  cases Option.some.inj (deployed.symm.trans created)
  rw [created] at checked
  have mixed := account requests (Bool.and_eq_true_iff.mp checked).1
  have size : qs.length = requests.length := by
    simpa only [List.length_map] using congrArg List.length (ServiceRoots.journalOrder ran)
  rw [inspect.ofRun ran] at mixed
  obtain ⟨_,view,coins,lp,_⟩ := mixed
  rw [size,List.take_length] at view
  have tests := Bool.and_eq_true_iff.mp ok
  refine ⟨a,item,created,links,qs,k,ran,size,view,fun b m => ?_,?_⟩
  · have one := coins b m
    rw [ite_eq_left (List.all_eq_true.mp tests.2 b m)] at one
    exact one
  · unfold AuthoredHistory at lp
    dsimp only at lp
    rw [ite_eq_left (List.all_eq_true.mp tests.1 token (.head _))] at lp
    exact lp

end FormalEVM.IR.Auto.Batch.JournalReplay
