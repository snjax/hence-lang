import FormalEVM.IR.Auto.Batch.FramePlan
import FormalEVM.IR.Auto.Batch.GetterGas
import FormalEVM.IR.Auto.Remote.Table
import FormalEVM.IR.Auto.Remote.Sequence.Table

namespace TestFramePlan
open FormalEVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof DSL.Fixed

private def plan (style : Bucket.Encoding) : Bucket.Plan :=
  { mode := .low, encoding := style,
    methods := [⟨0x01020304,100⟩, ⟨0x01020324,125⟩, ⟨0x12345600,180⟩] }

-- Both linear layouts have the same price. Checking a zero low byte
-- adds the short-input guard. Only an action acquires the lock.
example : Calls.frameCost (plan .linear8) 0x01020304 4 true 10000 = 10166 := by decide +kernel
example : Calls.frameCost (plan .linear16) 0x01020324 68 false 10000 = 10304 := by decide +kernel
example : Calls.frameCost (plan .linear8) 0x12345600 4 true 10000 = 10232 := by decide +kernel
example : Calls.frameCost (plan .linear8) 0x12345600 4 true 10000 ≠ 10210 := by decide +kernel

-- The first two selectors occupy one bucket. Count both comparisons,
-- the group's JUMPDEST and the selected encoding's header.
example : Calls.frameCost (plan .indexed) 0x01020324 68 false 10000 =
    115 + (40 + 1 + 44) + 29 + 105 + 10000 := by decide +kernel
example : Calls.frameCost (plan .absolute) 0x01020324 68 false 10000 =
    115 + (34 + 1 + 44) + 29 + 105 + 10000 := by decide +kernel

-- The precise entry fee is available only for the matching selector,
-- allowed value and sufficient length. Static entry blocks lock acquisition.
example {f : World.Frame} {h : Header} {p : Bucket.Plan} {body : Nat}
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (ok : Region.allowed h.size (World.Pure.input f)) :
    Calls.frameEstimate p h body = FixedEntry.fee p f h + (if h.view then 0 else 105) + body :=
  Calls.frameEstimate_eq hit ok

example {f : World.Frame} {j : World.Execution.State} (ro : f.readOnly = true) :
    ¬ Remote.Ready j f true := fun w => Bool.noConfusion (ro.symm.trans (w.writable rfl))

-- Use precisely the same bytes and replay hypotheses as the existing
-- table certifier. A mutability mismatch cannot enter via the hint.
variable {σ : Type} {c : EVM.Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
  {labels : List Nat} {d : Endpoint σ} {tag : Nat} {headers : List Header}
  {pre : σ → EVM.Storage.State → Prop} {encode : σ → List Nat}

example {t : Remote.Hint} (h : FixedEntry.Checked c p headers rows)
    (m : d.header ∈ headers) (s : EVM.jumpdests c = labels) (id : FixedEntry.tag d.header = tag)
    (checked : Remote.validate c p labels tag d.header.size t = true)
    (imp : Remote.Semantics pre encode d t) :
    Remote.Linked c p pre encode d ∧ Calls.ReadFunded c p pre encode d t.2 := by
  exact ⟨Remote.link h m s id (tr := t.2) (by rw [imp.1]; exact checked) imp.2,
    Calls.readFrameRuns h m s id (by rw [imp.1]; exact checked) imp.2⟩

example {t : Remote.Sequence.Trace} (h : FixedEntry.Checked c p headers rows)
    (m : d.header ∈ headers) (s : EVM.jumpdests c = labels) (id : FixedEntry.tag d.header = tag)
    (checked : Remote.Sequence.check c p labels tag d.header.size t = true)
    (imp : Remote.Sequence.Semantics pre encode d t) :
    Remote.Sequence.Linked c p pre encode d ∧ Calls.MoveFunded c p pre encode d t :=
  ⟨Remote.Sequence.link h m s id imp.1 checked imp.2,
    Calls.moveFrameRuns h m s id imp.1 checked imp.2⟩

private def scalar : WP.Trace := .next .zero (.next .load .word)
example : scalar.maxGas = 2115 := by decide +kernel
example : scalar.check [95,84,95,82,89,95,243] [] 0 = true := by decide +kernel
example : scalar.check [95,84,95,82,96,32,95,243] [] 0 = true := by decide +kernel
example : scalar.check [95,84,95,82,96,31,95,243] [] 0 = false := by decide +kernel
example : (WP.Trace.branch 17 .revert scalar).maxGas = 2125 := by decide +kernel
example : (WP.Trace.branch 17 scalar .revert).maxGas = 2125 := by decide +kernel

#print axioms Calls.getterEstimates
#print axioms Calls.readFrameRuns
#print axioms Calls.moveFrameRuns

end TestFramePlan
