import Hence.IR.Auto.Batch.MoveBudgets
import Hence.ThreePool.MoveForecast

/-! Predict any supported mutable path from the books of each checked prefix.
The runtime and DSL determine the rows. No minimum gas or price table is needed. -/
namespace Hence.ThreePool.MoveForecast
open IR.Auto IR.Auto.Batch FrameProof DSL.ThreePool ProjectReplay JournalReplay Participants
open Timed.Calls.MoveForecast (Snapshot allGas ReceiptsAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def targetMoves {live : LP.Scope} {token : World.Address} {books : List Book} {who : List Nat}
    (s : Snapshot (roles live token books who) shares) (owner : World.Address)
    (k : World.Execution.State) (a : Pool) (i : ServiceReplay.Request) :
    Option (Timed.Calls.Disposition Pool) := do
  let dom ← domain live token books who
  allGas dom s owner k a methods (Timed.Calls.MoveForecast.indices methods groups) i

def After (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : World.Address) (books : List Book) (requests : List ServiceReplay.Request)
    (initial : DSL.State) :=
    PrefixResult ThreePool.init code storage Ready peers txs roots token books requests
      fun who qs owner k s =>
        ∃ (dom : Leaf.Ledger.Domain) (p : Snapshot (roles dom.live token books who) shares),
          dom.keys = AddressBook.pairs who ∧ AccountsAt who books qs p.book ∧
          Extended (Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
            CurveLP.External.rejection) (CurveLP.Accepts .set_name) (Authored CurveLP.textSource)
            initial qs p.ledger ∧
          (roles dom.live token books who).Ready owner k p.book p.ledger ∧
          ∀ i r, targetMoves p owner k s i = some r → ReceiptsAt storage k i r

theorem everyBudget {token : World.Address} {initial : DSL.State}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (past : Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) requests)
    (origins : seeds ((ThreePool.init,code)::peers) txs books = true)
    (apart : MoveFrames.separated peers txs token books = true) :
    After peers txs roots token books requests initial := by
  refine MoveFrames.withBooks active past origins apart ?_
  intro who qs owner k s book dom ledger native image state nz _ paths keys path start
  refine ⟨dom,snapshot start,keys,paths,path,start,?_⟩
  intro i r hit
  obtain ⟨cfg,_,ok⟩ := Option.bind_eq_some_iff.mp hit
  exact Timed.Calls.MoveForecast.supported complete Ready.supplied Ready.closed installed.screened
    cfg (snapshot start) native image state nz start i r ok

end Hence.ThreePool.MoveForecast
