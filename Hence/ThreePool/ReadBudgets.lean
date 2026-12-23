import Hence.IR.Auto.Batch.ReadBudgets
import Hence.IR.Auto.Batch.ReadTotal
import Hence.ThreePool.ReadSupply
import Hence.IR.Auto.Batch.CoinTotal

/-! Every budget is covered on the two token and three LP query paths
after a checked journal prefix. No execution results feed the forecast. -/
namespace Hence.ThreePool.ReadForecast
open DSL.Fixed IR.Auto IR.Auto.Batch FrameProof DSL.ThreePool ProjectReplay JournalReplay Participants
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

/-- These policies constrain every reachable query, including those
    selected by an earlier token response. -/
def coinCall (s : Pool) (c : Context) (q : Request) :=
  q.method = Assets.balanceOf ∧ q.target ∈ [s.coins.x,s.coins.y,s.coins.z] ∧ q.args = [c.self]
def shareCall (s : Pool) (_ : Context) (q : Request) :=
  q.method = Assets.totalSupply ∧ q.target = s.token ∧ q.args = []

section
theorem coinRowsSafe : ∀ d ∈ pick methods remoteRows, Endpoint.StrictReads coinCall d := by
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | verify_strict_reads [coinCall,Pool.surplus,Pool.funds,Assets.read,Math.Triple.get]

theorem shareRowsSafe :
    ∀ d ∈ pick methods ReadGas.Shares.selected, Endpoint.StrictReads shareCall d := by
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | verify_strict_reads [shareCall,Pool.one,Pool.supply,Assets.read]

variable {owner : World.Address} {k : World.Execution.State} {s : Pool} {d : Endpoint Pool}
  {i : ServiceReplay.Request} {token : World.Address} {books : List Book}

theorem supportsCoins {who : List Nat} (book : Timed.Calls.Books)
    (pins : peerAddresses s = token.val :: books.map (·.token.val))
    (tracked : owner.val ∈ who)
    (direct : Coverage.Direct owner i.frame) :
    (coinReader books who book i).Supports
      (coinCall s (Surface.message (i.credit k) i.frame)) := by
  rintro q ⟨method,hit,args⟩ valid v
  rw [(List.cons.inj pins).2] at hit
  obtain ⟨b,mb,eq⟩ := List.mem_map.mp hit
  have bound : q.target < 2^160 := eq ▸ b.token.isLt
  refine Timed.Calls.ReadForecast.coins_total ReadGas.Coins.effects
    (Timed.Calls.ReadForecast.CoinReadable.ofParticipants bound
      ⟨b,mb,Fin.ext eq.symm⟩ (by rw [method]; exact .head _) valid ?_) v
  · change q.args = [i.frame.owner.val] at args
    simpa [args,direct.2] using tracked

theorem supportsShares {ledger : DSL.State} (valid : DSL.CurveLP.Valid ledger)
    (pins : peerAddresses s = token.val :: books.map (·.token.val)) :
    (shareReader token ledger valid i).Supports
      (shareCall s (Surface.message (i.credit k) i.frame)) := by
  rintro q ⟨method,hit,_⟩ accepted v
  exact supply valid v (hit.trans (List.cons.inj pins).1) method accepted

theorem resolveCoins {who : List Nat} (book : Timed.Calls.Books)
    (pins : peerAddresses s = token.val :: books.map (·.token.val))
    (tracked : owner.val ∈ who)
    (mem : d ∈ pick methods remoteRows) (admitted : NextResolved.envelope owner k d i 0) :
    ∃ r, targetCoins books who book owner k s i = some r := by
  exact Timed.Calls.ReadForecast.allGas_total (coinReader books who book) complete mem admitted
    (coinRowsSafe d mem) (supportsCoins book pins tracked admitted.1)

theorem resolveShares {ledger : DSL.State} (valid : DSL.CurveLP.Valid ledger)
    (pins : peerAddresses s = token.val :: books.map (·.token.val))
    (mem : d ∈ pick methods ReadGas.Shares.selected) (admitted : NextResolved.envelope owner k d i 0) :
    ∃ r, targetShares token ledger valid owner k s i = some r := by
  exact Timed.Calls.ReadForecast.allGas_total (shareReader token ledger valid) complete mem admitted
    (shareRowsSafe d mem) (supportsShares valid pins)
end

/-- Totality is a separate obligation from matching the receipt. A missing
    prediction cannot make a request pass the conformance check. -/
structure Budgets (rate : Header → Nat) (owner : World.Address) (k : World.Execution.State)
    (ids : List Nat) (covered : Prop)
    (target : ServiceReplay.Request → Option (Disposition Pool)) : Prop where
  total : covered → ∀ d ∈ pick methods ids, ∀ i, NextResolved.envelope owner k d i 0 →
    ∃ r, target i = some r
  replay : ∀ i r, target i = some r → ReceiptsAt storage rate k i r

theorem eligible :
    remoteRows.all (Coverage.remoteEligible groups) = true ∧
    ReadGas.Shares.selected.all (Coverage.remoteEligible groups) = true := by decide +kernel

def After (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : World.Address) (books : List Book) (requests : List ServiceReplay.Request)
    (initial : DSL.State) :=
    PrefixResult ThreePool.init code storage Ready peers txs roots token books requests
      fun who qs owner k s =>
        ∃ book, AccountsAt who books qs book ∧
          Budgets Timed.Calls.queryCost owner k remoteRows (owner.val ∈ who)
            (targetCoins books who book owner k s) ∧
          ∃ dom : Leaf.Ledger.Domain, dom.keys = AddressBook.pairs who ∧
            let l := Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
              CurveLP.External.rejection
            ∃ (ledger : DSL.State) (v : DSL.CurveLP.Valid ledger),
              Extended l (CurveLP.Accepts .set_name) (Authored CurveLP.textSource) initial qs ledger ∧
              Budgets peer.rate owner k ReadGas.Shares.selected True
                (targetShares token ledger v owner k s)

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
  intro who qs owner k s book dom ledger _ native image state nz pinned paths keys path start
  have lp : (Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
      CurveLP.External.rejection).ready k ledger := ⟨start.native,start.loaded,start.rep⟩
  have valid : DSL.CurveLP.Valid ledger := start.rep.1
  refine ⟨book,paths,⟨?_,?_⟩,dom,keys,ledger,valid,path,⟨?_,?_⟩⟩
  · exact fun tracked _ mem _ admitted => resolveCoins book pinned tracked mem admitted
  · intro i r hit
    refine Timed.Calls.ReadForecast.replay (coinReader books who book)
      complete Ready.supplied Ready.closed installed.screened native image state eligible.1 ?_ hit
    intro i direct depth r prog hs path
    exact Timed.Calls.ReadForecast.tokens (by rw [direct.2]; exact creditReady start.coins i)
      ReadGas.Coins.effects path
  · exact fun _ _ mem _ admitted => resolveShares valid pinned mem admitted
  · intro i r hit
    refine Timed.Calls.ReadForecast.replay (shareReader token ledger valid)
      complete Ready.supplied Ready.closed installed.screened native image state eligible.2 ?_ hit
    intro i direct depth r prog hs path
    have same : (CurveLP.External.withKeys dom).profile = peer.profile.atScope dom.live := rfl
    exact Timed.Calls.ReadForecast.leafRoute depth
      (LeafReads.predict same lp i (by rw [direct.2]; exact start.other) path)

end Hence.ThreePool.ReadForecast
