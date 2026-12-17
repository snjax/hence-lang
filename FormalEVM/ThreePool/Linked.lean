import FormalEVM.ThreePool.Roles
import FormalEVM.ThreePool.Lifetime
import FormalEVM.IR.Auto.Batch.RoleABI
import FormalEVM.IR.Auto.Batch.RoleNetwork
import FormalEVM.IR.Auto.Batch.RoleAssets
import FormalEVM.IR.Auto.Batch.TokenPeer
import FormalEVM.CurveLP.External
import FormalEVM.ThreePool.Rename

namespace FormalEVM.ThreePool
open DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed IR.Auto.FrameProof

/-- The actual code on the child frame selects which law can hold. -/
def effects : Remote.EffectLaw := fun caller req j f o =>
  CurveLP.External.profile.law caller req j f o ∨
  TokenPeer.law Token.code caller req j f o

/-- Roles identify the exact LP and underlying coin implementations, in
constructor order. The condition on deployed addresses remains explicit.
LP supply, mint and burn include the state representation and journal
under the method-specific validity and decoding hypotheses. AssetHistory
also carries both ledgers across invocations, from one representation
before activation, including any discarded tentative updates. NetworkRoles
covers every frame reached from an online pool. The separate LP entry for renaming metadata
is linked to the pool's actual gated owner getter. -/
def Linked (boot body lp coin : EVM.Bytes) : Prop :=
  lp = CurveLP.code ∧ coin = Token.code ∧
  Routes roles peerAddresses DSL.ThreePool.methods ∧
  exportsAll DSL.CurveLP.program.abi lpMethods = true ∧
  exportsAll DSL.Examples.Token.abi coinMethods = true ∧
  TokenPeer.Effects coinMethods coin ∧
  CurveLP.External.profile.Effects lpMethods ∧
  BoundRoles plan DSL.ThreePool.methods groups storage peerAddresses [lp,coin,coin,coin] effects ∧
  AssetHistory boot body creationPlan DSL.ThreePool.init peerAddresses [lp,coin,coin,coin]
    CurveLP.External.profile ∧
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
    groups Ready peerAddresses ∧
  (CurveLP.InstalledArguments lp ∧ CurveLP.InstalledGuard lp ∧ CurveLP.InstalledWrites lp ∧
    CurveLP.InstalledText lp ∧ Rename body lp) ∧
  NetworkRoles body Ready peerAddresses [lp,coin,coin,coin]

set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

theorem link (checked : Remote.networkChecks code roles
    [CurveLP.code,Token.code,Token.code,Token.code] = true) :
    Linked init code CurveLP.code Token.code := by
  have supplied := (Remote.networkPeers.sound ((Bool.and_eq_true _ _).mp checked).2).1
  have lp := CurveLP.External.effects (methods := lpMethods) (by decide +kernel)
  have coin := TokenPeer.effects (hs := coinMethods) (by decide +kernel)
  have lpService : Remote.Service effects lpMethods CurveLP.code :=
    lp.service.weaken (fun _ _ _ _ _ h => .inl h)
  have coinService : Remote.Service effects coinMethods Token.code :=
    coin.service.weaken (fun _ _ _ _ _ h => .inr h)
  have services : Remote.Services effects roles [CurveLP.code,Token.code,Token.code,Token.code] :=
    ⟨lpService,coinService,coinService,coinService,trivial⟩
  exact ⟨rfl,rfl,routed, by decide +kernel, by decide +kernel,
    coin,lp,certified.boundRoles routed services,
    certified.assetHistory (p := CurveLP.External.profile) fixedPeers routed
      supplied services
      (fun _ _ _ _ h same => ⟨h.1,h.2.same same⟩) (by decide +kernel),
    fun h v r => CurveLP.totalSupply h v r,
    CurveLP.mint, CurveLP.burnFrom,
    certified.totalWithRoles fixedPeers routed supplied,
    ⟨CurveLP.installedArguments,CurveLP.installedGuard,CurveLP.installedWrites,
      CurveLP.installedText, rename⟩, certified.network routed checked⟩

end FormalEVM.ThreePool
