import FormalEVM.IR.Auto.Batch.FramePlan
import FormalEVM.IR.Auto.Remote.Table
import FormalEVM.IR.Auto.Remote.Sequence.Table

namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM DSL.Fixed FrameProof

/-! Each entry retains the checked trace used to calculate the gas bound.
    A missing cost or an unequal manifest length rejects the schedule. -/
def costs {α β : Type} (estimate : β → α → Option Nat) (p : Bucket.Plan) :
    List (Endpoint σ) → List β → List α → Option (List Nat)
  | [], [], [] => some []
  | d::ds, h::hs, t::ts => do
    let body ← estimate h t
    let rest ← costs estimate p ds hs ts
    return frameEstimate p d.header body :: rest
  | _, _, _ => none

abbrev readGroupCosts (p : Bucket.Plan) (ds : List (Endpoint σ)) :=
  costs (fun (hs : List Header) (t : Remote.Hint) => readEstimate hs t.2) p ds

/-- Existing certificates use one external ABI per endpoint. -/
abbrev readCosts (p : Bucket.Plan) (ds : List (Endpoint σ)) (hs : List Header) :=
  readGroupCosts p ds (hs.map fun h => [h])

def readRows (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (ds : List (Endpoint σ)) (ts : List Remote.Hint) :=
  obligations (fun d t => ReadFunded c p pre encode d t.2) ds ts

theorem readSchedule {σ : Type} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ts : List Remote.Hint} {ds : List (Endpoint σ)}
    {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyWith Remote.validate c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Remote.Semantics pre encode) (pick ds indices) ts) :
    readRows c p pre encode (pick ds indices) ts := by
  unfold readRows
  apply certifyRows (bySize Remote.validate) ok scan wire bytes proofs
  intro d tag t h m s id checked imp
  exact readFrameRuns h m s id (by rw [imp.1]; exact checked) imp.2

abbrev moveCosts (p : Bucket.Plan) (ds : List (Endpoint σ)) :=
  costs (moveEstimate) p ds

def moveRows (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (ds : List (Endpoint σ)) (ts : List Remote.Sequence.Trace)
    (pricing : MovePricing := orderedMoves) :=
  obligations (fun d t => MoveFunded c p pre encode d t pricing) ds ts

theorem moveSchedule {σ : Type} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ts : List Remote.Sequence.Trace} {ds : List (Endpoint σ)}
    {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyWith Remote.Sequence.check c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Remote.Sequence.Semantics pre encode) (pick ds indices) ts)
    (pricing : MovePricing := orderedMoves) :
    moveRows c p pre encode (pick ds indices) ts pricing := by
  unfold moveRows
  apply certifyRows (bySize Remote.Sequence.check) ok scan wire bytes proofs
  intro d tag t h m s id checked imp
  exact moveFrameRuns h m s id imp.1 checked imp.2 pricing

end FormalEVM.IR.Auto.Batch.Timed.Calls
