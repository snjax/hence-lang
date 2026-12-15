import FormalEVM.ThreePool.Roles
import FormalEVM.ThreePool.Lifetime
import FormalEVM.IR.Auto.Batch.RoleABI
import FormalEVM.IR.Auto.Batch.TokenPeer
import FormalEVM.CurveLP.External

namespace FormalEVM.ThreePool
open DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed IR.Auto.FrameProof

/-- Roles identify the exact LP and underlying coin implementations, in
constructor order. The condition on deployed addresses remains explicit.
LP supply, mint and burn include the state representation and journal
under the method-specific validity and decoding hypotheses. -/
def Linked (boot body lp coin : EVM.Bytes) : Prop :=
  lp = CurveLP.code ∧ coin = Token.code ∧
  Routes roles peerAddresses DSL.ThreePool.methods ∧
  exportsAll DSL.CurveLP.program.abi lpMethods = true ∧
  exportsAll DSL.Examples.Token.abi coinMethods = true ∧
  TokenPeer.Effects coinMethods coin ∧
  CurveLP.External.profile.Effects lpMethods ∧
  (∀ {live i e st s}, LP.Decodes .totalSupply i → DSL.CurveLP.Valid s →
    CurveLP.Represents live st s →
    CurveLP.Realizes live e i false st s (⟨.success (DSL.LP.supply s), []⟩, s)) ∧
  (∀ {i e st live s}, CurveLP.Accepts .mint i → DSL.CurveLP.Valid s →
    CurveLP.Represents live st s → CurveLP.Realizes live e i false st s
      (if Token.arg i 4 < 2^160 then
        DSL.CurveLP.mintResult s e.caller (Token.arg i 4) (Token.arg i 36) e.static
       else DSL.LP.failed .empty s)) ∧
  (∀ {i e st live s}, CurveLP.Accepts .burnFrom i → DSL.CurveLP.Valid s →
    CurveLP.Represents live st s → CurveLP.Realizes live e i false st s
      (if Token.arg i 4 < 2^160 then
        DSL.CurveLP.burnResult s e.caller (Token.arg i 4) (Token.arg i 36) e.static
       else DSL.LP.failed .empty s)) ∧
  TotalWithChecks (fun images ns => Remote.pins images ns [lp,coin,coin,coin] = true)
    boot body creationPlan DSL.ThreePool.init storage Bounds plan DSL.ThreePool.methods
    groups Ready peerAddresses

set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

theorem link (checked : Remote.checks roles [CurveLP.code,Token.code,Token.code,Token.code] = true) :
    Linked init code CurveLP.code Token.code :=
  ⟨rfl,rfl,routed, by decide +kernel, by decide +kernel,
    TokenPeer.effects (by decide +kernel), CurveLP.External.effects (by decide +kernel),
    fun h v r => CurveLP.totalSupply h v r,
    CurveLP.mint, CurveLP.burnFrom,
    certified.totalWithRoles fixedPeers routed (Remote.suppliesOfChecks checked)⟩

end FormalEVM.ThreePool
