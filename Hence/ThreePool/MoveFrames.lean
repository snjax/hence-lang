import Hence.IR.Auto.Batch.JournalMoves
import Hence.ThreePool.LocalFrames
import Hence.ThreePool.MoveGas
import Hence.ThreePool.LiquidityGas
import Hence.ThreePool.Lifetime
import Hence.ThreePool.Peers
import Hence.ThreePool.ShareReads
import Hence.CurveLP.Wire
import Hence.CurveLP.Text

namespace Hence.ThreePool.MoveFrames
open IR.Auto IR.Auto.Batch FrameProof DSL.ThreePool ProjectReplay JournalReplay Participants
open Timed.Calls (MoveEstimate)
open ReadGas.Shares (peer)

set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

def coinRows := sequenceRows ++ tradeRows
def mixedRows := depositRows ++ removeRows ++ imbalanceRows ++ singleWriteRows

def simple : Moves.Table false peer code plan Ready storage (pick methods coinRows) :=
  Moves.append (Moves.narrow (multi:=false) MoveGas.checked (by intro a t h; pool_widths h))
    (Moves.narrow (multi:=false) MoveGas.tradeChecked (by intro a t h; pool_widths h))

def mixed : Moves.Table true peer code plan Ready storage (pick methods mixedRows) :=
  let dep := Moves.narrow (multi:=true) (peer:=peer) (pre:=Ready)
    LiquidityGas.depositChecked (by intro a t h; pool_widths h)
  let remove := Moves.narrow (multi:=true) (peer:=peer) (pre:=Ready)
    LiquidityGas.removeChecked (by intro a t h; pool_widths h)
  let imbalance := Moves.narrow (multi:=true) (peer:=peer) (pre:=Ready)
    LiquidityGas.imbalanceChecked (by intro a t h; pool_widths h)
  let single := Moves.narrow (multi:=true) (peer:=peer) (pre:=Ready)
    LiquidityGas.singleChecked (by intro a t h; pool_widths h)
  Moves.append (Moves.append (Moves.append dep remove) imbalance) single

def prices := do
  let x ← simple
  let y ← mixed
  return x.val ++ y.val

open Lean in
def listed : List MoveEstimate := by
  run_tac
    let rows ← (prices.getD []).toArray.mapM fun b =>
      `(⟨$(quote b.signature),$(quote b.body),$(quote b.frame)⟩)
    Elab.Tactic.evalTactic (← `(tactic| exact [$rows,*]))

/-- In addition to each table's proofs, require a disjoint cover of all
    endpoint indices, independent of their ordering in the four tables. -/
def partition :=
  (LocalFrames.selected ++ remoteRows ++ ReadGas.Shares.selected ++ coinRows ++ mixedRows).mergeSort
    == List.range methods.length

def layout (bs : List MoveEstimate) :=
  let ids := coinRows ++ mixedRows
  partition && (pick methods ids).all (fun d => !d.header.view)
    && ((pick methods ids).map (·.header.canonical) == bs.map (·.signature))

-- Keep trace search and pricing out of the delivery statement.
def priced (bs : List MoveEstimate) := (prices == some bs) && layout bs

def separated (peers : Images) (txs : List Transaction) (token : World.Address) (books : List Book) :=
  (locate ((ThreePool.init,code)::peers) txs).any fun d =>
    decide (d.request.addr.val ≠ 0 ∧ token ≠ d.request.addr) &&
      (books.all fun b => token != b.token) &&
      installedRoles creationPlan DSL.ThreePool.init peerAddresses
        (token.val :: books.map (·.token.val)) d

def After (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : World.Address) (books : List Book) (requests : List ServiceReplay.Request)
    (initial : DSL.State) (bs : List MoveEstimate) :=
  layout bs = true ∧
  PrefixResult ThreePool.init code storage Ready peers txs roots token books requests
    fun who qs owner k s =>
      peerAddresses s = token.val :: books.map (·.token.val) ∧
      ∃ book, AccountsAt who books qs book ∧
        ∃ dom : Leaf.Ledger.Domain, dom.keys = AddressBook.pairs who ∧
          let l := Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
            CurveLP.External.rejection
          let mix := LiquidityGas.roles dom.live token (coins books) (coinKeys who)
          ∃ ledger, Extended l (CurveLP.Accepts .set_name) (Authored CurveLP.textSource)
              initial qs ledger ∧ mix.Ready owner k book ledger ∧
            ∃ xs ys, bs = xs ++ ys ∧
              obligations (Moves.Next storage false mix owner book ledger k s) (pick methods coinRows) xs ∧
              obligations (Moves.Next storage true mix owner book ledger k s) (pick methods mixedRows) ys

/-- Project both peer ledgers once for any next-call certificate, independently
    of timing tables and of the request's gas limit. -/
theorem withBooks {token : World.Address} {initial : DSL.State}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    {claim : List Nat → List ServiceReplay.RecordedCall → World.Address →
      World.Execution.State → Pool → Prop}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (past : Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) requests)
    (origins : seeds ((ThreePool.init,code)::peers) txs books = true)
    (apart : separated peers txs token books = true)
    (applyClaim : ∀ who qs owner k s book (dom : Leaf.Ledger.Domain) ledger,
      ready who books = true →
      World.Calls.precompile owner = false → k.ledger.code owner = code →
      Ready s (World.Execution.project k owner) → owner.val ≠ 0 →
      peerAddresses s = token.val :: books.map (·.token.val) →
      AccountsAt who books qs book → dom.keys = AddressBook.pairs who →
      Extended (Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
        CurveLP.External.rejection) (CurveLP.Accepts .set_name) (Authored CurveLP.textSource)
        initial qs ledger →
      (LiquidityGas.roles dom.live token (coins books) (coinKeys who)).Ready owner k book ledger →
      claim who qs owner k s) :
    PrefixResult ThreePool.init code storage Ready peers txs roots token books requests claim := by
  refine prefixResult active past ThreePool.certified ?_
  intro d found who qs j k s domainOK native image state origin accounts leaf
  simp only [separated,found,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at apart
  obtain ⟨apart,same⟩ := apart
  have bound := installedRoles.after fixedPeers same origin
  have sites : ∀ b ∈ books, b.token ≠ d.request.addr ∧ World.Calls.precompile b.token = false := by
    simp only [seeds,found,Option.any_some] at origins
    intro b mem
    have seed := List.all_eq_true.mp origins b mem
    obtain ⟨ne,_,ok,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp seed).1
    exact ⟨ne,ok⟩
  obtain ⟨book,paths,start⟩ := coinBooks sites accounts
  obtain ⟨dom,keys,_,ledger,path,lp⟩ := leaf
  let mix := LiquidityGas.roles dom.live token (coins books) (coinKeys who)
  have funded : mix.Ready d.request.addr k book ledger := by
    refine ⟨start,?_,apart.1.2,lp.1,lp.2.1,lp.2.2⟩
    rintro ⟨b,mem,equal⟩
    have diff := List.all_eq_true.mp apart.2 b mem
    exact (show token ≠ b.token by simpa using diff) equal
  exact applyClaim who qs _ k s book dom ledger domainOK native image state apart.1.1 bound paths keys path funded

theorem afterPrefix {bs : List MoveEstimate} {token : World.Address} {initial : DSL.State}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (past : Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) requests)
    (origins : seeds ((ThreePool.init,code)::peers) txs books = true)
    (complete : priced bs = true) (apart : separated peers txs token books = true) :
    After peers txs roots token books requests initial bs := by
  refine ⟨(Bool.and_eq_true_iff.mp complete).2,withBooks active past origins apart ?_⟩
  intro who qs owner k s book dom ledger _ native image state nz pins paths keys path funded
  simp only [priced,layout,Bool.and_eq_true,beq_iff_eq] at complete
  obtain ⟨pricesEq,⟨_,writers⟩,_⟩ := complete
  rw [show pick methods (coinRows ++ mixedRows) =
      pick methods coinRows ++ pick methods mixedRows from List.filterMap_append,
      List.all_append,Bool.and_eq_true] at writers
  simp only [prices,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at pricesEq
  obtain ⟨xs,_,ys,_,rfl⟩ := pricesEq
  exact ⟨pins,book,paths,dom,keys,ledger,path,funded,xs.val,ys.val,rfl,
    Moves.nextRows Ready.closed installed.screened native image state nz funded
      writers.1 xs.property,
    Moves.nextRows Ready.closed installed.screened native image state nz funded
      writers.2 ys.property⟩

end Hence.ThreePool.MoveFrames
