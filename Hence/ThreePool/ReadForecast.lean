import Hence.IR.Auto.Batch.ReadQuote
import Hence.ThreePool.MoveForecast

/-! Select a verified ThreePool read schedule, then resolve each query
from the token or share ledger at the end of the covered prefix. -/
namespace Hence.ThreePool.ReadForecast
open IR.Auto IR.Auto.Batch FrameProof DSL.ThreePool ProjectReplay JournalReplay Participants
open Timed.Calls (ReadEstimate Disposition Books)
open ReadGas.Shares (peer)
open Timed.Calls.ReadForecast (Reader estimate)

attribute [local irreducible] World.Execution.run
set_option maxHeartbeats 1000000

def coinReader (books : List Book) (who : List Nat) (book : Books)
    (_ : ServiceReplay.Request) : Reader (σ:=Pool)
      (Timed.Calls.PredictedReads coinMethods (coins books) (coinKeys who) book) :=
  Timed.Calls.ReadForecast.coins coinMethods (coins books) (coinKeys who) book
    (fun t => by change Decidable (∃ b ∈ books, t = b.token); infer_instance)
    (fun _ k => by change Decidable (k ∈ AddressBook.cells who); infer_instance)

def shareReader (token : World.Address) (ledger : DSL.State) (valid : DSL.CurveLP.Valid ledger)
    (i : ServiceReplay.Request) : Reader (σ:=Pool)
      (LeafReads peer token i.frame.owner ledger) :=
  Timed.Calls.ReadForecast.leaf MoveForecast.shares token i.frame.owner ledger valid

def quoteCoins (books : List Book) (who : List Nat) (book : Books)
    (owner : World.Address) (k : World.Execution.State) (a : Pool) (bs : List ReadEstimate) :=
  estimate (coinReader books who book) owner k a (pick methods remoteRows) bs

def quoteShares (token : World.Address) (ledger : DSL.State) (valid : DSL.CurveLP.Valid ledger)
    (owner : World.Address) (k : World.Execution.State) (a : Pool) (bs : List ReadEstimate) :=
  estimate (shareReader token ledger valid) owner k a (pick methods ReadGas.Shares.selected) bs

def Receipts (k : World.Execution.State)
    (quote : ServiceReplay.Request → Option (Disposition Pool)) :=
  ∀ i r, quote i = some r →
    ∃ o, ServiceReplay.driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      o.exit.success = r.success ∧ PredictedExit storage i.frame.owner (i.credit k) r o

variable {bs : List ReadEstimate} {token : World.Address} {initial : DSL.State}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}

theorem afterCoins (ok : ReadAfter ThreePool.init code plan methods storage Ready
    peers txs roots token books requests coinMethods remoteRows ReadGas.Coins.traces bs) :
    PrefixResult ThreePool.init code storage Ready peers txs roots token books requests
      fun who qs owner k a =>
        ∃ book, AccountsAt who books qs book ∧
          Timed.Calls.Ready (coins books) (coinKeys who) owner k book ∧
          Receipts k (quoteCoins books who book owner k a bs) := by
  obtain ⟨dep,trace,last,image,ran,ready,direct,inside,all⟩ := ok.2
  refine ⟨dep,trace,last,image,ran,ready,direct,inside,?_⟩
  intro who admitted xs roots covered
  obtain ⟨a,pre,exactState,book,past,start,rows⟩ := all who admitted xs roots covered
  exact ⟨a,pre,exactState,book,past,start,fun _ _ hit =>
    Timed.Calls.ReadForecast.estimated (coinReader books who book) rows hit⟩

theorem afterShares (ok : LeafAfter ThreePool.init code plan methods storage Ready
    peers txs roots token books requests CurveLP.External.withKeys initial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) peer Leaf.Ledger.Domain.live
      ReadGas.Shares.selected ReadGas.Shares.hints bs) :
    PrefixResult ThreePool.init code storage Ready peers txs roots token books requests
      fun who qs owner k a =>
        ∃ dom : Leaf.Ledger.Domain, dom.keys = AddressBook.pairs who ∧
          let l := Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
            CurveLP.External.rejection
          ∃ (ledger : DSL.State) (v : DSL.CurveLP.Valid ledger),
            Extended l (CurveLP.Accepts .set_name) (Authored CurveLP.textSource) initial qs ledger ∧
            l.ready k ledger ∧ Receipts k (quoteShares token ledger v owner k a bs) := by
  obtain ⟨dep,trace,last,image,ran,ready,direct,inside,all⟩ := ok.2
  refine ⟨dep,trace,last,image,ran,ready,direct,inside,?_⟩
  intro who admitted xs roots covered
  obtain ⟨a,pre,exactState,dom,keys,_,ledger,past,start,rows⟩ := all who admitted xs roots covered
  have valid : DSL.CurveLP.Valid ledger := start.2.2.1
  exact ⟨a,pre,exactState,dom,keys,ledger,valid,past,start,fun _ _ hit =>
    Timed.Calls.ReadForecast.estimated (shareReader token ledger valid) rows hit⟩

end Hence.ThreePool.ReadForecast
