import Hence.IR.Auto.Batch.ReadBudgets
import Hence.ThreePool.ReadForecast

/-! Every budget is covered on the two token and three LP query paths
after a checked journal prefix. No execution results feed the forecast. -/
namespace Hence.ThreePool.ReadForecast
open IR.Auto IR.Auto.Batch FrameProof DSL.ThreePool ProjectReplay JournalReplay Participants
open Timed.Calls (Disposition Books)
open ReadGas.Shares (peer)
open Timed.Calls.ReadForecast (allGas ReceiptsAt)

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

def targetCoins (books : List Book) (who : List Nat) (book : Books)
    (owner : World.Address) (k : World.Execution.State) (s : Pool) :=
  allGas (coinReader books who book) owner k s methods remoteRows

def targetShares (token : World.Address) (ledger : DSL.State) (valid : DSL.CurveLP.Valid ledger)
    (owner : World.Address) (k : World.Execution.State) (s : Pool) :=
  allGas (shareReader token ledger valid) owner k s methods ReadGas.Shares.selected

def Budgets (rate : DSL.Fixed.Header → Nat) (k : World.Execution.State)
    (target : ServiceReplay.Request → Option (Disposition Pool)) :=
  ∀ i r, target i = some r → ReceiptsAt storage rate k i r

theorem eligible :
    remoteRows.all (Coverage.remoteEligible groups) = true ∧
    ReadGas.Shares.selected.all (Coverage.remoteEligible groups) = true := by decide +kernel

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
    PrefixResult ThreePool.init code storage Ready peers txs roots token books requests
      fun who qs owner k s =>
        ∃ book, AccountsAt who books qs book ∧
          Budgets Timed.Calls.queryCost k (targetCoins books who book owner k s) ∧
          ∃ dom : Leaf.Ledger.Domain, dom.keys = AddressBook.pairs who ∧
            let l := Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
              CurveLP.External.rejection
            ∃ (ledger : DSL.State) (v : DSL.CurveLP.Valid ledger),
              Extended l (CurveLP.Accepts .set_name) (Authored CurveLP.textSource) initial qs ledger ∧
              Budgets peer.rate k (targetShares token ledger v owner k s) := by
  refine prefixResult active past Ready.closed ?_
  intro d found who qs j k s native image state accounts leaf
  simp only [MoveFrames.separated,found,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at apart
  have sites : ∀ b ∈ books, b.token ≠ d.request.addr ∧ World.Calls.precompile b.token = false := by
    simp only [seeds,found,Option.any_some] at origins
    intro b mem
    have seed := List.all_eq_true.mp origins b mem
    obtain ⟨ne,_,ok,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp seed).1
    exact ⟨ne,ok⟩
  obtain ⟨book,paths,start⟩ := coinBooks sites accounts
  obtain ⟨dom,keys,_,ledger,path,lp⟩ := leaf
  have valid : DSL.CurveLP.Valid ledger := lp.2.2.1
  refine ⟨book,paths,?_,dom,keys,ledger,valid,path,?_⟩
  · intro i r hit
    refine Timed.Calls.ReadForecast.replay (coinReader books who book)
      complete Ready.supplied Ready.closed installed.screened native image state eligible.1 ?_ hit
    intro i direct depth r prog hs path
    exact Timed.Calls.ReadForecast.tokens (by rw [direct.2]; exact creditReady start i)
      ReadGas.Coins.effects path
  · intro i r hit
    refine Timed.Calls.ReadForecast.replay (shareReader token ledger valid)
      complete Ready.supplied Ready.closed installed.screened native image state eligible.2 ?_ hit
    intro i direct depth r prog hs path
    have same : (CurveLP.External.withKeys dom).profile = peer.profile.atScope dom.live := rfl
    exact Timed.Calls.ReadForecast.leafRoute depth
      (LeafReads.predict same lp i (by rw [direct.2]; exact apart.1.2) path)

end Hence.ThreePool.ReadForecast
