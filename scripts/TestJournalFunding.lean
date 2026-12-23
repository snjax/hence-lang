import Hence.IR.Auto.Batch.JournalFunding
import Hence.ThreePool.Lifetime
import Hence.ThreePool.ShareReads
import Hence.CurveLP.Wire
import Hence.CurveLP.Text

/-! Use the same activation and participant certificates as linked verification.
    Neither the request list nor the addresses of the deployed peers are fixtures. -/
namespace Hence.TestJournalFunding
open IR.Auto IR.Auto.Batch FrameProof ProjectReplay JournalReplay
open DSL.ThreePool ThreePool ThreePool.ReadGas.Coins
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def budgets : List Timed.Calls.ReadEstimate := [
  ⟨"admin_balances(uint256)", [Assets.balanceOf], 9298, 9505⟩,
  ⟨"donate_admin_fees()", List.replicate 3 Assets.balanceOf, 89833, 90134⟩]

private theorem measured : table code Token.code = some budgets := by native_decide

-- Both methods have the same peer interface. Swapping rows must not
-- transfer the smaller gas guarantee to the three-query action.
example : table code Token.code ≠ some budgets.reverse ∧
    table code Token.code traces.reverse = none := by native_decide

example {scope : Type} {token : World.Address} {catalog : Catalogs} {initial : DSL.State}
    {p : Dynamic.TextSource scope} {accepts : ExceptionSet} {rejection : Rejects catalog accepts}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (origins : seeds ((ThreePool.init,code)::peers) txs books = true)
    (past : Participants.Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books catalog initial p accepts rejection requests) :
    Participants.ReadAfter ThreePool.init code plan methods storage Ready peers txs roots token books
      requests coinMethods remoteRows traces budgets :=
  Participants.readAfter active origins past ThreePool.certified
    (by intro a t h; pool_widths h) installed.screened effects funded measured

namespace Ledger
open ThreePool.ReadGas ThreePool.ReadGas.Shares

private def expected : List Timed.Calls.ReadEstimate := [
  ⟨"get_virtual_price()", [Assets.totalSupply], 271730, 271948⟩,
  ⟨"calc_token_amount(uint256[3],bool)", [Assets.totalSupply], 447550, 447779⟩,
  ⟨"calc_withdraw_one_coin(uint256,int128)", [Assets.totalSupply], 445248, 445477⟩]

private theorem checkedPrices : prices code CurveLP.code = some expected := by native_decide

-- All three methods read the same getter. Each needs its own client path.
example : prices code Token.code = none ∧
    Shares.peer.table code plan methods Shares.selected hints.reverse CurveLP.code = none ∧
    Shares.peer.table code plan methods Shares.selected hints.tail CurveLP.code = none := by
  native_decide

example {token : World.Address} {initial : DSL.State}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (past : Participants.Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) requests) :
    Participants.LeafAfter ThreePool.init code plan methods storage Ready peers txs roots token books
      requests CurveLP.External.withKeys initial CurveLP.textSource (CurveLP.Accepts .set_name)
      (fun _ => CurveLP.External.rejection) Shares.peer Leaf.Ledger.Domain.live
      Shares.selected hints expected :=
  Participants.leafAfter active past ThreePool.certified installed.screened Leaf.Ledger.Domain.live
    (fun _ => rfl) (by native_decide) allFunded checkedPrices

end Ledger

end Hence.TestJournalFunding
