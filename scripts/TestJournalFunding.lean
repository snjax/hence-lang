import Hence.IR.Auto.Batch.JournalFunding
import Hence.ThreePool.Lifetime
import Hence.ThreePool.ReadGas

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
  Participants.readAfter active origins past Ready.closed
    (by intro a t h; pool_widths h) installed.screened effects funded measured

end Hence.TestJournalFunding
