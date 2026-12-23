import Hence.IR.Auto.Batch.MoveQuote
import Hence.ThreePool.MoveForecast

namespace Hence.ThreePool.MoveForecast
open IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls FrameProof
open Timed.Calls.MoveForecast ProjectReplay JournalReplay Participants
open DSL.ThreePool MoveFrames

set_option maxHeartbeats 1000000
attribute [local irreducible] World.Execution.run

/-- Forecast a raw paid or free request, including path selection and
the price check. Uses the same two row families as MoveFrames.After. -/
def quoteRequest {live : LP.Scope} {token : World.Address} {books : List Book} {who : List Nat}
    (s : Snapshot (roles live token books who) shares) (owner : World.Address)
    (k : World.Execution.State) (a : Pool) (bs : List MoveEstimate)
    (i : ServiceReplay.Request) : Option (Disposition Pool) := do
  let dom ← domain live token books who
  estimate dom s owner k a (pick methods coinRows) (pick methods mixedRows) bs i

/-- For every retained prefix, the client and peer books are shared by
all future queries. A checked result implies the exact EVM exit and, for
rejections, restoration of the whole credited state before fee settlement. -/
theorem after {bs : List MoveEstimate} {token : World.Address} {initial : DSL.State}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    (ok : After peers txs roots token books requests initial bs) :
    PrefixResult ThreePool.init code storage ThreePool.Ready peers txs roots token books requests
      fun who qs owner k a =>
        ∃ (dom : Leaf.Ledger.Domain) (s : Snapshot (roles dom.live token books who) shares),
          dom.keys = AddressBook.pairs who ∧ AccountsAt who books qs s.book ∧
          (roles dom.live token books who).Ready owner k s.book s.ledger ∧
          ∀ i r, quoteRequest s owner k a bs i = some r →
            ∃ o, ServiceReplay.driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
              o.exit.success = r.success ∧ PredictedExit storage i.frame.owner (i.credit k) r o := by
  obtain ⟨dep,trace,last,image,ran,ready,direct,inside,all⟩ := ok.2
  refine ⟨dep,trace,last,image,ran,ready,direct,inside,?_⟩
  intro who admitted xs roots covered
  obtain ⟨a,pre,exactState,_,book,past,dom,keys,ledger,_,start,us,vs,eq,left,right⟩ :=
    all who admitted xs roots covered
  refine ⟨a,pre,exactState,dom,snapshot start,keys,past,start,?_⟩
  intro i r test
  obtain ⟨cfg,_,hit⟩ := Option.bind_eq_some_iff.mp test
  exact Timed.Calls.MoveForecast.estimated cfg (snapshot start) eq left right hit

end Hence.ThreePool.MoveForecast
