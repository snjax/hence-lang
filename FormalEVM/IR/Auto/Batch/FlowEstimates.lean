import FormalEVM.IR.Auto.FlowBound
import FormalEVM.IR.Auto.Batch.MoveEstimates
import FormalEVM.IR.Auto.Narrow

/-! Local, guarded actions. Unlike an external-call estimate this threshold
also bounds failing DSL outcomes. ABI validation, the lock, and the write
mode are premises, so no prediction about a nested call is needed. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-- The action prefix is either a guard or a zero-slot probe. The common
ceiling reserves the full guard price and covers a release, STOP or denial.
The checked trace certifies which exit is valid for the selected prefix. -/
def priceLocal (c : Bytes) (p : Bucket.Plan) (h : Header) (tr : FrameProof.Flow) (count : Nat) :
    Option MoveEstimate :=
  if h.view = false ∧ (p.methods.all fun m => decide (m.tag ≠ FixedEntry.tag h) ||
      FrameProof.guards c (Bucket.body m.pc h.size + 9*count) ||
      Region.sees c (Bucket.body m.pc h.size + 9*count) [.op 95,.op 95,.op 93]) = true then
    tr.localLimit.map fun cost =>
      let body := cost + 104 + 25*count
      ⟨h.canonical,body,frameEstimate p h body⟩
  else none

variable {σ : Type} {pre : σ → Storage.State → Prop} {post : PostFor σ}
    {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ds : List (Endpoint σ)}

def LocalFunded (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (post : PostFor σ) (d : Endpoint σ) (tr : FrameProof.Flow) (count : Nat) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {b : MoveEstimate},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    WidthGuard.accepted d.header (World.Pure.input f) = true →
    Remote.Ready j f true → pre a (project j f.owner) →
    priceLocal c p d.header tr count = some b →
    BoundedReceipt j f (post d a (Surface.message j f) (World.Pure.input f) (project j f.owner)) b.frame

private theorem bounded {j : State} {f : World.Frame} {m : Bucket.Method}
    {tr : FrameProof.Flow} {extra count : Nat} {h : Header} {Q : LocalPost} {b : MoveEstimate}
    (path : Prefix p h (Bucket.body m.pc h.size + 9*count) j f extra)
    (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (allow : Region.allowed h.size (World.Pure.input f)) (ready : Remote.Ready j f true)
    (mode : tr.guarded (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt))
      false (Bucket.body m.pc h.size + 9*count) = true)
    (model : FrameProof.Models j f Q tr [] (project j f.owner))
    (charge : extra ≤ 25*count)
    (price : priceLocal (j.ledger.code f.codeAt) p h tr count = some b) :
    BoundedReceipt j f Q b.frame := by
  unfold priceLocal at price
  split at price <;> try contradiction
  rename_i enabled
  obtain ⟨gas,cost,rfl⟩ := Option.map_eq_some_iff.mp price
  simp only [Flow.guarded,Bool.or_eq_true,Bool.and_eq_true] at mode
  rcases mode with ⟨lock,check⟩|⟨probe,check⟩
  · refine path.bounded native ready (acquireOf lock) check model cost ?_
    simp only [frameEstimate_eq hit allow,enabled.1,Bool.false_eq_true,↓reduceIte]
    omega
  · simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at probe
    refine path.boundedProbe native ready ⟨probe.1,probe.2.1,probe.2.2⟩ check model cost ?_
    simp only [frameEstimate_eq hit allow,enabled.1,Bool.false_eq_true,↓reduceIte]
    omega

def flowRows (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop) (post : PostFor σ)
    (ds : List (Endpoint σ)) (ts : List FrameProof.Flow) :=
  obligations (fun d t => LocalFunded c p pre post d t 0) ds ts

theorem flowSchedule {ts : List FrameProof.Flow}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : FrameProof.verify c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (ImplementsPost pre post) (pick ds indices) ts) :
    flowRows c p pre post (pick ds indices) ts := by
  unfold flowRows
  apply certifyRows (bySize FrameProof.check) ok scan wire bytes proofs
  intro d tag t h _ _ id checked imp j f a b img native hit allow clean ready rep price
  simp only [bySize,FrameProof.check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨m,mem,⟨eq,gate⟩,mode⟩ := checked
  have path := dispatch h img ready.free mem gate (hit.trans (id.trans eq.symm)) allow
  subst labels c
  exact bounded (extra:=0) (count:=0) path native hit allow ready
    mode (imp j f a _ rep) (by decide) price

def widthRows (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop) (post : PostFor σ)
    (ds : List (Endpoint σ)) (ts : List WidthGuard.Trace) :=
  obligations (fun d t => LocalFunded c p pre post d t.flow t.tests.length) ds ts

private theorem widthsLimit (i : Input) (ts : List WidthGuard.Test) :
    WidthGuard.charge i ts ≤ 25*ts.length := by
  induction ts with
  | nil => simp [WidthGuard.charge]
  | cons t ts ih =>
    simp only [WidthGuard.charge,List.length_cons]
    split <;> omega

theorem widthSchedule {ts : List WidthGuard.Trace}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyWith WidthGuard.check c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (WidthGuard.Implements pre post) (pick ds indices) ts) :
    widthRows c p pre post (pick ds indices) ts := by
  unfold widthRows
  apply certifyRows (bySize WidthGuard.check) ok scan wire bytes proofs
  intro d tag t h _ _ id checked imp j f a b img native hit allow clean ready rep price
  simp only [bySize,WidthGuard.check,WidthGuard.checkAs,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨m,mem,⟨⟨eq,gate⟩,widths⟩,mode⟩ := checked
  have path := WidthGuard.route h img native ready.free mem gate (hit.trans (id.trans eq.symm))
    allow widths imp.1
  dsimp only at path
  rw [ite_eq_left clean] at path
  subst labels c
  exact bounded (count:=t.tests.length) path native hit allow ready
    mode (imp.2 j f a _ rep clean) (widthsLimit _ _) price

def flowEstimates {ts : List FrameProof.Flow} (proof : flowRows c p pre post ds ts) :=
  estimateRows (ds:=ds) (ts:=ts) (meaning:=fun d t => LocalFunded c p pre post d t 0)
    (fun h t => priceLocal c p h t 0) proof

def widthEstimates {ts : List WidthGuard.Trace} (proof : widthRows c p pre post ds ts) :=
  estimateRows (ds:=ds) (ts:=ts)
    (meaning:=fun d t => LocalFunded c p pre post d t.flow t.tests.length)
    (fun h t => priceLocal c p h t.flow t.tests.length) proof

end FormalEVM.IR.Auto.Batch.Timed.Calls
