import Hence.IR.Auto.Batch.JournalLocal
import Hence.ThreePool.GetterGas
import Hence.ThreePool.QueryGas
import Hence.ThreePool.LocalGas
import Hence.ThreePool.Lifetime

/-! Price every local row using the existing checker for its trace family.
The common invariant and the dispatch partition supply all other premises. -/
namespace Hence.ThreePool.LocalFrames
open IR.Auto IR.Auto.Batch FrameProof Timed.Calls DSL.ThreePool
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

def selected := readRows ++ quoteA ++ quoteRows ++ admin ++ applying ++ scheduled ++ freezeA ++ changeA

def checked : Local.Table code Ready (pick methods selected) :=
  let fields := Local.getters (pre:=Ready) GetterGas.checked (fun h => h.getters)
  let amp := Local.queries (pre:=Ready) QueryGas.ampChecked (by intro a t h; pool_widths h)
  let quotes := Local.queries (pre:=Ready) QueryGas.quotesChecked (by intro a t h; pool_widths h)
  let writes := Local.actions (pre:=Ready) id (fun _ => []) LocalGas.writesChecked (fun h => h.fits)
  let applying := Local.actions (pre:=Ready) id (fun _ => []) LocalGas.applyChecked
    (by intro a t h; pool_widths h)
  let proposals := Local.actions (pre:=Ready) WidthGuard.Trace.flow WidthGuard.Trace.tests
    LocalGas.proposalChecked (fun h => ⟨h.fits,h.words⟩)
  let freeze := Local.actions (pre:=Ready) id (fun _ => []) LocalGas.freezeChecked
    (by intro a t h; pool_widths h)
  let ramp := Local.actions (pre:=Ready) id (fun _ => []) LocalGas.scheduleChecked
    (by intro a t h; pool_widths h)
  let views := Local.append (Local.append fields amp) quotes
  let admin := Local.append (Local.append (Local.append views writes) applying) proposals
  Local.append (Local.append admin freeze) ramp

def prices := checked.map (·.val)

theorem next {bs : List Local.Budget} {owner : World.Address} {k : World.Execution.State} {s : Pool}
    (found : prices = some bs) (layout : Local.valid methods groups selected bs = true)
    (native : World.Calls.precompile owner = false) (image : k.ledger.code owner = code)
    (state : Ready s (World.Execution.project k owner)) :
    obligations (JournalReplay.Participants.NextLocal owner k s) (pick methods selected) bs := by
  obtain ⟨sub,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact JournalReplay.Participants.nextLocalRows complete Ready.supplied Ready.closed
    installed.screened native image state (Bool.and_eq_true_iff.mp layout).2 sub.property

open ProjectReplay JournalReplay

-- Freeze the proposed numbers as literals. The delivery statement and report
-- use this list. The proof checks every literal against a certified estimate.
open Lean in
def listed : List Local.Budget := by
  run_tac
    let rows ← (prices.getD []).toArray.mapM fun b =>
      `(⟨$(quote b.signature),$(quote b.body),$(quote b.frame),$(quote b.write)⟩)
    Elab.Tactic.evalTactic (← `(tactic| exact [$rows,*]))

def priced (bs : List Local.Budget) :=
  (prices == some bs) && Local.valid methods groups selected bs

theorem afterPrefix {bs : List Local.Budget} {scope : Type} {token : World.Address} {catalog : Catalogs} {initial : DSL.State}
    {p : Dynamic.TextSource scope} {accepts : ExceptionSet} {rejection : Rejects catalog accepts}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (past : Participants.Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books catalog initial p accepts rejection requests)
    (complete : priced bs = true) :
    Participants.LocalAfter ThreePool.init code methods groups storage Ready peers txs roots
      token books requests selected bs := by
  obtain ⟨found,layout⟩ := Bool.and_eq_true_iff.mp complete
  refine ⟨layout,Participants.prefixResult active past ThreePool.certified ?_⟩
  intro d _ _ _ _ k s _ native image state _ _ _
  exact next (eq_of_beq found) layout native image state

end Hence.ThreePool.LocalFrames
