import FormalEVM.Token.Issue
import FormalEVM.Stable.Deployment
import FormalEVM.Stable.System
import FormalEVM.V1.Creation

namespace FormalEVM.Stable.Creation
open World World.Execution EVM.Deployment
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def deployGas (access : AccessList) := 413592 + accessFee access

/-- The successful branch is possible precisely for a zero-value deployment
    paying the intrinsic fee, constructor work and full runtime deposit. -/
theorem created_iff {sender addr value gas paid : Nat} {access : AccessList}
    {rt : EVM.Bytes} {post : EVM.Storage.State} :
    EVM.Deployment.run init sender addr value gas access = .created rt post paid ↔
      value = 0 ∧ deployGas access ≤ gas ∧ rt = code ∧
        post = initial addr access ∧ paid = deployGas access := by
  rw [deployment.receipt]
  unfold deployGas
  constructor
  · intro ok
    split at ok
    next zero =>
      unfold install at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      next high =>
        cases ok
        exact ⟨zero,Nat.le_of_not_gt high,rfl,rfl,rfl⟩
    next =>
      unfold EVM.Deployment.reject at ok
      split at ok <;> first | contradiction | split at ok <;> contradiction
  · rintro ⟨rfl,high,rfl,rfl,rfl⟩
    rw [ite_eq_left rfl,install,ite_eq_right (by omega),ite_eq_right (Nat.not_lt_of_ge high)]

theorem ready (sender addr gas : Nat) (access : AccessList) (creator : sender < 2^160)
    (funded : deployGas access ≤ gas) :
    EVM.Deployment.run init sender addr 0 gas access =
        .created code (initial addr access) (deployGas access) ∧
      DSL.Examples.Stable.initializes sender [] {result := .success 0} DSL.empty ∧
      DSL.Examples.Stable.Valid DSL.empty ∧ StorageRep (initial addr access) DSL.empty ∧
      (initial addr access).logs = [] ∧ (initial addr access).refund = 0 := by
  have step := (DSL.Examples.Stable.deploy_iff
    (out := {result := .success 0}) (next := DSL.empty) creator).mpr ⟨rfl,rfl⟩
  exact ⟨created_iff.mpr ⟨rfl,funded,rfl,rfl,rfl⟩,step,DSL.Examples.Stable.Valid.initial,
    emptyStorage _ (fun _ => rfl),rfl,rfl⟩

abbrev Request := V1.Creation.Request

/-- Four independently checked receipts initialize a fresh ledger for the
    next transaction. The profile supplies the deployment addresses.
    Transaction-local logs, refund, slot warmth and locks begin anew. -/
def activate (pool one two three : Receipt) : Option State :=
  match pool,one,two,three with
  | .created p s _, .created a t _, .created b u _, .created c v _ =>
    let storage := fun who : Address =>
      if who = 257 then s.current else if who = 30 then t.current
      else if who = 40 then u.current else if who = 50 then v.current else fun _ => 0
    let image := fun who : Address =>
      if who = 257 then p else if who = 30 then a
      else if who = 40 then b else if who = 50 then c else []
    let nonce := fun who : Address =>
      if who = 257 ∨ who = 30 ∨ who = 40 ∨ who = 50 then 1 else 0
    some {ledger := {state := {current := storage, original := storage}, code := image, nonce}}
  | _, _, _, _ => none

def model (one two three : Request) : System :=
  ⟨DSL.empty,seededBooks (fun _ => DSL.empty) (DSL.Examples.Token.deployed one.creator.val)
    (DSL.Examples.Token.deployed two.creator.val) (DSL.Examples.Token.deployed three.creator.val)⟩

/-- No global hash-injectivity hypothesis. Each balance minted during
    deployment must be separate only from the other cells in its scope. -/
theorem bootstrapWith (A B C : Token.External.Issue)
    (pool one two three : Request) (k : Scopes)
    (nzA : one.creator.val ≠ 0) (nzB : two.creator.val ≠ 0) (nzC : three.creator.val ≠ 0)
    (sepA : Token.Apart (k 30) (.balance one.creator.val))
    (sepB : Token.Apart (k 40) (.balance two.creator.val))
    (sepC : Token.Apart (k 50) (.balance three.creator.val))
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : A.cost one.creator.val 30 one.access ≤ one.gas) (fundsB : B.cost two.creator.val 40 two.access ≤ two.gas)
    (fundsC : C.cost three.creator.val 50 three.access ≤ three.gas) :
    ∃ j, activate (pool.deploy init 257) (one.deploy A.init 30)
          (two.deploy B.init 40) (three.deploy C.init 50) = some j ∧
        Linked k j (model one two three) ∧
        j.ledger.state.original = j.ledger.state.current ∧
        (∀ who slot, j.ledger.state.transient who slot = 0) ∧
        j.ledger.state.logs = [] ∧ j.ledger.state.refund = 0 ∧ j.depth = 0 := by
  obtain ⟨p,_,_,rep,_,_⟩ := ready _ 257 _ _ pool.creator.isLt funds
  obtain ⟨_, a,ra⟩ := A.deploy _ 30 _ _ (k 30) nzA one.creator.isLt fundsA sepA
  obtain ⟨_, b,rb⟩ := B.deploy _ 40 _ _ (k 40) nzB two.creator.isLt fundsB sepB
  obtain ⟨_, c,rc⟩ := C.deploy _ 50 _ _ (k 50) nzC three.creator.isLt fundsC sepC
  unfold V1.Creation.Request.deploy
  rw [p,a,b,c]
  refine ⟨_,rfl,?_,rfl,fun _ _ => rfl,rfl,rfl,rfl⟩
  refine ⟨rfl,?_,rep.stable rfl,?_,Custody.initial ?_⟩
  · rintro _ (rfl|rfl|rfl)
    · exact A.profile
    · exact B.profile
    · exact C.profile
  · rintro _ (rfl|rfl|rfl) k hk
    · exact ra k hk
    · exact rb k hk
    · exact rc k hk
  · rintro _ (rfl|rfl|rfl)
    · exact Vault.Asset.initial one.creator.isLt nzA
    · exact Vault.Asset.initial two.creator.isLt nzB
    · exact Vault.Asset.initial three.creator.isLt nzC

theorem bootstrap (pool one two three : Request) (k : Scopes)
    (nzA : one.creator.val ≠ 0) (nzB : two.creator.val ≠ 0) (nzC : three.creator.val ≠ 0)
    (sepA : Token.Apart (k 30) (.balance one.creator.val))
    (sepB : Token.Apart (k 40) (.balance two.creator.val))
    (sepC : Token.Apart (k 50) (.balance three.creator.val))
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : one.assetPrice 30 ≤ one.gas) (fundsB : two.assetPrice 40 ≤ two.gas)
    (fundsC : three.assetPrice 50 ≤ three.gas) :
    ∃ j, activate (pool.deploy init 257) (one.deploy Token.init 30)
          (two.deploy Token.init 40) (three.deploy Token.init 50) = some j ∧
        Linked k j (model one two three) ∧
        j.ledger.state.original = j.ledger.state.current ∧
        (∀ who slot, j.ledger.state.transient who slot = 0) ∧
        j.ledger.state.logs = [] ∧ j.ledger.state.refund = 0 ∧ j.depth = 0 :=
  bootstrapWith Token.External.fixed Token.External.fixed Token.External.fixed
    pool one two three k nzA nzB nzC sepA sepB sepC funds fundsA fundsB fundsC

end FormalEVM.Stable.Creation
