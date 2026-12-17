import FormalEVM.IR.Auto.Batch.JournalHandoff

/-! Composition rule for a role held by the client. Admissibility of the
    suffix is determined from its envelopes, without running it. -/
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

/-- Only the first call is executed. No claim is made on an empty series. -/
def setupScope (d : Option Deployment) (token : Address) (key : Nat) : List Request → Bool
  | [] => false
  | i :: xs => d.any fun a => handoff a token key i && afterHandoff a token xs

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
    (Bool.and_eq_true_iff.mp start).1).1).1
  have mixed := runAll (i::xs) (by
    rw [show i::xs = [i] ++ xs from rfl]
    exact (show direct a ([i] ++ xs) = true from by
      unfold direct
      rw [List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨directOne,(Bool.and_eq_true_iff.mp rest).1⟩))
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

end FormalEVM.IR.Auto.Batch.JournalReplay
