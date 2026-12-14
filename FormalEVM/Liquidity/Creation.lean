import FormalEVM.Liquidity.Deployment
import FormalEVM.Liquidity.System
import FormalEVM.V1.Creation

namespace FormalEVM.Liquidity.Creation
open World World.Execution EVM.Deployment
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def deployGas (access : AccessList) := 367131 + accessFee access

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
      DSL.Examples.Liquidity.initializes sender [] {result := .success 0} DSL.empty ∧
      DSL.Examples.Liquidity.Reachable DSL.empty ∧ Represents (initial addr access) DSL.empty ∧
      (initial addr access).logs = [] ∧ (initial addr access).refund = 0 := by
  have step := (deployment.initSpec sender (by simpa [DSL.Ty.fits] using creator)
    {result := .success 0} DSL.empty).mpr ⟨rfl,rfl⟩
  exact ⟨created_iff.mpr ⟨rfl,funded,rfl,rfl,rfl⟩,step,.create step,
    blank (fun _ => rfl),rfl,rfl⟩

/-- Both pair profiles install the three actual deployment receipts
    into the same address layout. Only persistent data crosses the
    transaction boundary. The CREATE addresses are profile inputs. -/
abbrev activate := V1.Creation.activate
abbrev Request := V1.Creation.Request

def model (left right : Request) : System :=
  ⟨DSL.empty,DSL.Examples.Token.deployed left.creator.val,
    DSL.Examples.Token.deployed right.creator.val⟩

/-- The three literal creation images suffice to establish the runtime
    invariant. Separation is required only for the minted balance in
    each token. Other alias hypotheses belong to individual requests. -/
theorem bootstrap (pool left right : Request) (k : Scopes)
    (nzA : left.creator.val ≠ 0) (nzB : right.creator.val ≠ 0)
    (sepA : Token.Apart k.left (.balance left.creator.val))
    (sepB : Token.Apart k.right (.balance right.creator.val))
    (funds : deployGas pool.access ≤ pool.gas)
    (fundsA : left.assetPrice 30 ≤ left.gas) (fundsB : right.assetPrice 40 ≤ right.gas) :
    ∃ j, activate (pool.deploy init 256) (left.deploy Token.init 30) (right.deploy Token.init 40) =
          some j ∧ Linked k j (model left right) ∧
        j.ledger.state.original = j.ledger.state.current ∧
        (∀ who slot, j.ledger.state.transient who slot = 0) ∧
        j.ledger.state.logs = [] ∧ j.ledger.state.refund = 0 ∧ j.depth = 0 := by
  obtain ⟨p,_,reachable,rep,_,_⟩ := ready _ 256 _ _ pool.creator.isLt funds
  obtain ⟨a,_,_,_,ra⟩ := Token.Creation.ready _ 30 _ _ k.left nzA left.creator.isLt fundsA
  obtain ⟨b,_,_,_,rb⟩ := Token.Creation.ready _ 40 _ _ k.right nzB right.creator.isLt fundsB
  unfold V1.Creation.Request.deploy
  rw [p,a,b]
  refine ⟨_,rfl,?_,rfl,fun _ _ => rfl,rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,rep.same (fun _ _ => rfl),
    fun c hc => ra.mpr sepA c hc,fun c hc => rb.mpr sepB c hc,
    Custody.initial reachable (Vault.Asset.initial left.creator.isLt nzA)
      (Vault.Asset.initial right.creator.isLt nzB)⟩

end FormalEVM.Liquidity.Creation
