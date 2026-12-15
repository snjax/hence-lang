import FormalEVM.ThreePool.Roles
import FormalEVM.ThreePool.Lifetime
import FormalEVM.IR.Auto.Batch.RoleABI
import FormalEVM.IR.Auto.Batch.TokenPeer
import FormalEVM.CurveLP.Ledger

namespace FormalEVM.ThreePool
open DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed IR.Auto.FrameProof

/-- Roles identify the exact LP and underlying coin implementations, in
constructor order. The condition on deployed addresses remains explicit.
The LP supply read has a model theorem. For LP mint/burn this certificate
establishes ABI and execution coverage, not their ledger effects. -/
def Linked (boot body lp coin : EVM.Bytes) : Prop :=
  lp = CurveLP.code ∧ coin = Token.code ∧
  Routes roles peerAddresses DSL.ThreePool.methods ∧
  exportsAll DSL.CurveLP.program.abi lpMethods = true ∧
  exportsAll DSL.Examples.Token.abi coinMethods = true ∧
  TokenPeer.Effects coinMethods coin ∧
  (∀ {live i e st s}, LP.Decodes .totalSupply i → DSL.CurveLP.Valid s →
    CurveLP.Represents live st s →
    CurveLP.Realizes live e i false st s (⟨.success (DSL.LP.supply s), []⟩, s)) ∧
  TotalWithChecks (fun images ns => Remote.pins images ns [lp,coin,coin,coin] = true)
    boot body creationPlan DSL.ThreePool.init storage Bounds plan DSL.ThreePool.methods
    groups Ready peerAddresses

set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

theorem link (checked : Remote.checks roles [CurveLP.code,Token.code,Token.code,Token.code] = true) :
    Linked init code CurveLP.code Token.code :=
  ⟨rfl,rfl,routed, by decide +kernel, by decide +kernel,
    TokenPeer.effects (by decide +kernel), fun h v r => CurveLP.totalSupply h v r,
    certified.totalWithRoles fixedPeers routed checked⟩

end FormalEVM.ThreePool
