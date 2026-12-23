import Hence.ThreePool.ReadBudgets
import Hence.IR.Auto.Batch.ReadSuccess

/-!
The two price tables come from the installed runtimes. The source plans
come from the accepted DSL without looking at those prices or at a receipt.
Both forecasts use the same pool and peer states after every covered prefix.
-/
namespace Hence.ThreePool.ReadForecast
open DSL.Fixed IR.Auto IR.Auto.Batch FrameProof DSL.ThreePool ProjectReplay JournalReplay Participants
open Timed.Calls (ReadEstimate)
open Timed.Calls.ReadForecast (SourcePlan FundedRows fundedRows)
open ReadGas.Shares (peer)

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

def coinPlan : SourcePlan (pick methods remoteRows) := by
  infer_read_plan [Pool.surplus,Pool.funds,Assets.read]

def sharePlan : SourcePlan (pick methods ReadGas.Shares.selected) := by
  infer_read_plan [Pool.one,Pool.supply,Assets.read]

def FundedAfter (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : World.Address) (books : List Book) (requests : List ServiceReplay.Request)
    (initial : DSL.State) (prices fees : List ReadEstimate) :=
  ReadGas.Coins.table code Token.code = some prices ∧
  ReadGas.Shares.prices code CurveLP.code = some fees ∧
  PrefixResult ThreePool.init code storage Ready peers txs roots token books requests
    fun who qs owner k s =>
      ∃ book, AccountsAt who books qs book ∧
        (owner.val ∈ who → FundedRows storage owner k s (pick methods remoteRows)
          prices (coinReader books who book)) ∧
        ∃ dom : Leaf.Ledger.Domain, dom.keys = AddressBook.pairs who ∧
          let l := Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
            CurveLP.External.rejection
          ∃ (ledger : DSL.State) (v : DSL.CurveLP.Valid ledger),
            Extended l (CurveLP.Accepts .set_name) (Authored CurveLP.textSource) initial qs ledger ∧
            FundedRows storage owner k s (pick methods ReadGas.Shares.selected)
              fees (shareReader token ledger v)

theorem fundedAfter {token : World.Address} {initial : DSL.State}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    {prices fees : List ReadEstimate}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (past : Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) requests)
    (origins : seeds ((ThreePool.init,code)::peers) txs books = true)
    (apart : MoveFrames.separated peers txs token books = true)
    (measured : ReadGas.Coins.table code Token.code = some prices)
    (quoted : ReadGas.Shares.prices code CurveLP.code = some fees)
    (coinHeaders : coinPlan.aligned (ReadGas.Coins.table code Token.code) = true)
    (shareHeaders : sharePlan.aligned (ReadGas.Shares.prices code CurveLP.code) = true) :
    FundedAfter peers txs roots token books requests initial prices fees := by
  rw [measured] at coinHeaders
  rw [quoted] at shareHeaders
  refine ⟨measured,quoted,MoveFrames.withBooks active past origins apart ?_⟩
  intro who qs owner k s book dom ledger _ native image state _ pinned paths keys path start
  have valid : DSL.CurveLP.Valid ledger := start.rep.1
  refine ⟨book,paths,?_,dom,keys,ledger,valid,path,?_⟩
  · intro tracked
    exact fundedRows (coinReader books who book) coinPlan complete coinHeaders coinRowsSafe
      (nextReadRows Ready.closed (by intro a t h; pool_widths h) installed.screened
        ReadGas.Coins.effects native image state start.coins
        (Timed.Calls.readEstimates_funded ReadGas.Coins.funded measured))
      (fun _ direct => supportsCoins book pinned tracked direct)
  · have lp : ((CurveLP.External.withKeys dom).peer token ()).ready k ledger :=
      ⟨start.native,start.loaded,start.rep⟩
    exact fundedRows (shareReader token ledger valid) sharePlan complete shareHeaders shareRowsSafe
      (nextLeafRows (peer := peer) (scope := dom.live) Ready.closed installed.screened
        native image state rfl lp start.other (peer.table_funded ReadGas.Shares.allFunded quoted))
      (fun _ _ => supportsShares valid pinned)

end Hence.ThreePool.ReadForecast
