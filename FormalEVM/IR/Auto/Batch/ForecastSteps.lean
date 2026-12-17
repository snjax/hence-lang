import FormalEVM.IR.Auto.Batch.ForecastReceipt
import FormalEVM.IR.Auto.Batch.PairExecuted

/-! Compute a series from the source. Both client state and token ownership
    advance before the next request. Compare the complete call dialogue with
    observations from the independently executed bytecode. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

structure Prediction where
  answer : Answer
  dialogue : List (Request × Nat)
  closing : Ledger

variable {σ : Type}

/-- Hints for computing a candidate series. The final history certificate
    checks the actual bytes independently of how these budgets were chosen. -/
structure SeriesRow (σ : Type) where
  reads : Bool
  endpoint : Endpoint σ
  schedule : List Header
  frame : Nat

def forSeries {c : Bytes} {pre : σ → Storage.State → Prop} (r : Row c pre) : SeriesRow σ :=
  ⟨r.reads, r.endpoint, r.schedule, r.frame⟩

/-- Preserve holes in sparse price tables until after matching source indices. -/
def localRows (ds : List (Endpoint σ)) (ids : List Nat)
    (prices : List (Option (String × Nat))) : Option (List (SeriesRow σ)) := do
  guard (ids.length == prices.length)
  let rows ← (ids.zip prices).mapM fun (i,price) => do
    let d ← ds[i]?
    let some (name,frame) := price | return none
    guard (d.header.canonical == name && frame > 0)
    return some (SeriesRow.mk d.header.view d [] frame)
  return rows.filterMap id

def projectAll (b : Batch) (rows : List (SeriesRow σ)) :
    σ → Ledger → Nat → List Query → Option (List Prediction)
  | _, _, _, [] => some []
  | s, l, last, q::qs => do
    guard (last ≤ q.timestamp ∧ q.timestamp < modulus)
    let i : Input := ⟨q.data,0⟩
    let [row] := rows.filter (fun row => Region.sig i == FixedEntry.tag row.endpoint.header)
      | none
    let d := row.endpoint
    guard (Region.allowed d.header.size i)
    let args := Surface.params d.header i
    guard (d.header.accepts args)
    let prog := d.admit s ⟨q.sender.val,b.client.val,q.timestamp⟩ args
    let step ← predict b.peers b.client row.reads l row.schedule prog
    guard (accepts (d.header.outputs.flatMap Field.layout) step.result.values)
    let answer := Answer.mk d.header.canonical row.frame step.result.values
        (row.schedule.map (·.canonical)) step.cells
    let tail ← projectAll b rows step.result.state step.closing q.timestamp qs
    return ⟨answer,step.dialogue,step.closing⟩ :: tail

def requestFrame (b : Batch) (q : Query) (a : Answer) : Invocation :=
  ⟨direct b q a.frame, some {
    timestamp := ⟨q.timestamp % modulus, Nat.mod_lt _ (by decide)⟩
    warm := fun x => x == q.sender || x == b.client || World.Calls.precompile x}⟩

def route (b : Batch) (xs : List Prediction) :=
  (b.requests.zip xs).map fun (q,x) => requestFrame b q x.answer

theorem routed (b : Batch) (xs : List Prediction) : ∀ i ∈ route b xs,
    Coverage.Direct b.client i.frame := by
  intro i hi
  obtain ⟨⟨q,x⟩,_,rfl⟩ := List.mem_map.mp hi
  exact ⟨rfl,rfl⟩

def matchesChild (b : Batch) (request : Request × Nat) (o : Observation) : Bool :=
  let r := request.1
  r.method.accepts r.args && accepts (r.method.outputs.flatMap Field.layout) [request.2] &&
  decide (o.kind = (if r.method.view then .staticCall else .call 0) ∧
    o.frame.owner.val = r.target ∧ o.frame.codeAt = o.frame.owner ∧
    o.frame.readOnly = r.method.view ∧ o.frame.value = 0 ∧ o.frame.sender = b.client ∧
    o.frame.data = Remote.calldata r ∧ o.exit = .returned (payload [request.2]))

def reconcile (b : Batch) :
    List Query → List Prediction → List Outcome → Option (List Quote)
  | [], [], [] => some []
  | q::qs, p::ps, o::os => do
    guard (p.answer.returns.all Atom.uint.accepts)
    guard (o.exit = .returned (payload p.answer.returns))
    guard (p.dialogue.length = o.observed.length)
    guard ((p.dialogue.zipWith (matchesChild b) o.observed).all id)
    let tail ← reconcile b qs ps os
    return (p.answer,bill q p.answer.frame o) :: tail
  | _, _, _ => none

/-- Check every seeded or accessed token cell at every transaction boundary,
    including cells that will not be read again. Hash each key once per batch. -/
def aligned (b : Batch) (ps : List Prediction) (rs : List Outcome) : Bool :=
  let keys := seeded b ++ ps.flatMap (·.answer.cells)
  let slots := (SlotIndex.unique keys).map fun (t,cell) => (t, cell.key, cell.slot)
  ps.length == rs.length && (ps.zip rs).all fun (p,o) =>
    slots.all fun (t,key,slot) => o.pending.ledger.state.current t slot == p.closing.val t key

/-- Every prediction has a matching receipt. At each boundary all seeded
    and accessed cells agree with the DSL ledger, even after the last use. -/
def Aligned (b : Batch) (ps : List Prediction) (rs : List Outcome) : Prop :=
  ps.length = rs.length ∧
    ∀ p o, (p,o) ∈ ps.zip rs → ∀ t cell, (t,cell) ∈ seeded b ++ ps.flatMap (·.answer.cells) →
      o.pending.ledger.state.current t cell.slot = p.closing.val t cell.key

theorem aligned.sound {b : Batch} {ps : List Prediction} {rs : List Outcome}
    (ok : aligned b ps rs = true) : Aligned b ps rs := by
  simp only [aligned,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.forall_mem_map,
    Prod.forall,SlotIndex.mem_unique] at ok
  exact ok

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
