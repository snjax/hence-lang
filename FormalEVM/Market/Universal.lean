import FormalEVM.Market.AutoNetwork
import FormalEVM.IR.Auto.ServiceUniversal
import FormalEVM.IR.Auto.TokenOrigins

/-! An input-quantified interface for installed instances. Distinct keys
    need distinct slots only on the actual footprint of each history. -/
namespace FormalEVM.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay DSL.Exchange.Full

variable {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}
  {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}

def domain (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) :
    ServiceRoots.Checks.DomainRule (checks lp exchange actions boot body base total) where
  ambient u f := (Exchange.ambient u f).Valid
  covers := inputsOfMember

/-- One check per owner, computed on calls actually made, including calls
    that reverted or whose parents discarded the result. -/
def poolKeys (roots : List Bundle.Item) (qs : List RecordedCall) : Bool :=
  roots.all fun d => keysOk (ServiceRoots.Checks.footprint d.target qs)

def PoolConflict (roots : List Bundle.Item) (qs : List RecordedCall) : Prop :=
  ∃ d ∈ roots, Conflict (ServiceRoots.Checks.footprint d.target qs)

theorem poolKeys.conflict {qs} (bad : poolKeys roots qs = false) : PoolConflict roots qs := by
  obtain ⟨d,mem,fail⟩ := List.all_eq_false.mp bad
  exact ⟨d,mem,keysOk.conflict fail⟩

def TokenConflict (ks : List Token.Cell) : Prop :=
  ∃ a ∈ ks, ∃ b ∈ ks, a.slot = b.slot ∧ a.key ≠ b.key

def Results (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State)
    (xs : List Request) : Prop :=
  let c := checks lp exchange actions boot body base total
  ∃ qs k, driveJournal j xs = some (qs,k) ∧
    qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
    k.ledger.code = j.ledger.code ∧ ServiceNetwork.Observed plan qs k ∧
    (∀ q ∈ qs, q.frame.codeAt = q.frame.owner ∧ Coverage.Network q.entry q.frame) ∧
    (if poolKeys roots qs then c.Projected roots plan j xs qs k else PoolConflict roots qs) ∧
    (∀ x ∈ tokens, let ks := TokenPeers.cells x creator [] qs
      if TokenPeers.separate ks then TokenPeers.Accounted x creator j qs k else TokenConflict ks)

/-- Vary the entry policy while keeping every execution and DSL guarantee identical. -/
def UniversalFor (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State)
    (allowed : Domain) : Prop :=
  ∀ xs, ServiceRoots.Admits plan allowed Coverage.Ordinary j xs →
    Results lp exchange actions boot body base total roots plan creator tokens j xs

def Universal (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State) : Prop :=
  let c := checks lp exchange actions boot body base total
  UniversalFor lp exchange actions boot body base total roots plan creator tokens j
    (c.ReachableDomain (domain lp exchange actions boot body base total) roots)

theorem universal (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (subset : roots ⊆ plan) (rules : ∀ d ∈ roots, (networkSpec lp exchange actions boot body base total).Rule d)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j) :
    Universal lp exchange actions boot body base total roots plan creator tokens j := by
  intro xs fit
  obtain ⟨qs,k,ran,ordered,code,seen,all,models⟩ :=
    ServiceRoots.Checks.universal (checks lp exchange actions boot body base total)
      (domain lp exchange actions boot body base total) installed linked subset rules fit
  refine ⟨qs,k,ran,ordered,code,seen,all,?_,?_⟩
  · split
    · next ok => exact models fun d m => keysOk.sound (List.all_eq_true.mp ok d m)
    · next bad => exact poolKeys.conflict (Bool.eq_false_iff.mpr bad)
  · intro x m
    dsimp only
    split
    · next ok =>
      exact TokenPeers.fromOrigin (origins x m) ran (fun q h => (all q h).1)
        (TokenPeers.separate.sound ok)
    · next bad => exact TokenPeers.separate.conflict bad

def Deployments (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) : Prop :=
  ∀ {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State},
    Bundle.Installed plan j → (∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) →
    roots ⊆ plan → (∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) →
    (∀ x ∈ tokens, TokenPeers.Origin x creator j) →
    Universal lp exchange actions boot body base total roots plan creator tokens j

theorem Required.deployments (h : Required lp exchange actions boot body base total) :
    Deployments lp exchange actions boot body base total := by
  intro roots plan creator tokens j installed linked subset images origins
  exact universal installed linked subset
    (fun d m => h.networkRule d (images d m).1 (images d m).2) origins

structure NetworkCertified (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    : Prop extends Certified lp exchange actions boot body base total where
  networks : Deployments lp exchange actions boot body base total

theorem Required.withNetworks (h : Required lp exchange actions boot body base total) :
    NetworkCertified lp exchange actions boot body base total :=
  ⟨h.certify,h.deployments⟩

theorem tokenOrigin {d : Bundle.Item} {l : Bundle.Ledger} {nonce}
    (cert : Bundle.Certified creator nonce plan) (dep : Bundle.Deployed creator l plan j)
    (mem : d ∈ plan) (image : d.image = Token.code)
    (post : d.post = Token.Creation.installed creator.val d.target.val (EVM.Deployment.initial d.target.val d.access)) :
    TokenPeers.Origin d.target creator j :=
  ⟨Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 10) cert.valid.1.1),cert.valid.native mem,
    (dep.installed d mem).trans image,((dep.state d mem).2.trans (congrArg EVM.Storage.State.current post)).trans rfl⟩

end FormalEVM.Market.Replay
