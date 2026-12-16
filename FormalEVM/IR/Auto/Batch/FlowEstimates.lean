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

/-- Actions can acquire, probe or begin with a forced write. The common
ceiling reserves the full guard price and covers the selected reply or denial.
The checked trace certifies which exit is valid for the selected prefix. -/
def priceLocal (c : Bytes) (p : Bucket.Plan) (h : Header) (tr : FrameProof.Flow) (count : Nat)
    (ack : Bool := false) :
    Option MoveEstimate :=
  if h.view = false ∧ (p.methods.all fun m => decide (m.tag ≠ FixedEntry.tag h) ||
      FrameProof.guards c (Bucket.body m.pc h.size + 9*count) ||
      Region.sees c (Bucket.body m.pc h.size + 9*count) [.op 95,.op 95,.op 93] ||
      (tr.forcesWrite && tr.check c (jumpdests c) false ack (Bucket.body m.pc h.size + 9*count))) = true then
    tr.localLimit.map fun cost =>
      let body := cost + exitCap ack + 25*count
      ⟨h.canonical,body,frameEstimate p h body⟩
  else none

variable {σ : Type} {pre : σ → Storage.State → Prop} {post : PostFor σ}
    {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ds : List (Endpoint σ)}

/-- The required storage cells may depend on the caller and on calldata.
Only the cells used in this invocation need to represent the DSL state. -/
def LocalFundedFor (c : Bytes) (p : Bucket.Plan) (pre : WidthGuard.InputPre σ)
    (post : PostFor σ) (d : Endpoint σ) (tr : FrameProof.Flow) (count : Nat)
    (ack : Bool := false) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {b : MoveEstimate},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    WidthGuard.accepted d.header (World.Pure.input f) = true →
    Remote.Ready j f true → pre f a (project j f.owner) →
    priceLocal c p d.header tr count ack = some b →
    BoundedReceipt j f (post d a (Surface.message j f) (World.Pure.input f) (project j f.owner)) b.frame ack

def LocalFunded (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (post : PostFor σ) (d : Endpoint σ) (tr : FrameProof.Flow) (count : Nat) (ack : Bool := false) :=
  LocalFundedFor c p (fun _ => pre) post d tr count ack

private theorem bounded {j : State} {f : World.Frame} {m : Bucket.Method}
    {tr : FrameProof.Flow} {ack : Bool} {extra count : Nat} {h : Header} {Q : LocalPost} {b : MoveEstimate}
    (path : Prefix p h (Bucket.body m.pc h.size + 9*count) j f extra)
    (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (allow : Region.allowed h.size (World.Pure.input f)) (ready : Remote.Ready j f true)
    (mode : tr.guarded (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt))
      ack (Bucket.body m.pc h.size + 9*count) = true)
    (model : FrameProof.Models j f Q tr [] (project j f.owner))
    (charge : extra ≤ 25*count)
    (price : priceLocal (j.ledger.code f.codeAt) p h tr count ack = some b) :
    BoundedReceipt j f Q b.frame ack := by
  unfold priceLocal at price
  split at price <;> try contradiction
  rename_i enabled
  obtain ⟨gas,cost,rfl⟩ := Option.map_eq_some_iff.mp price
  simp only [Flow.guarded,Bool.or_eq_true,Bool.and_eq_true] at mode
  rcases mode with (⟨lock,check⟩|⟨probe,check⟩)|⟨_,check⟩
  · refine path.bounded native ready (acquireOf lock) check model cost ?_
    simp only [frameEstimate_eq hit allow,enabled.1,Bool.false_eq_true,↓reduceIte]
    omega
  · simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at probe
    refine path.boundedProbe native ready ⟨probe.1,probe.2.1,probe.2.2⟩ check model cost ?_
    simp only [frameEstimate_eq hit allow,enabled.1,Bool.false_eq_true,↓reduceIte]
    omega
  · refine path.boundedDirect native ready check model cost ?_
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
    (ds : List (Endpoint σ)) (ts : List WidthGuard.Trace)
    (ack : Header → Bool := fun _ => false) :=
  obligations (fun d t => LocalFunded c p pre post d t.flow t.tests.length (ack d.header)) ds ts

private theorem widthsLimit (i : Input) (ts : List WidthGuard.Test) :
    WidthGuard.charge i ts ≤ 25*ts.length := by
  induction ts with
  | nil => simp [WidthGuard.charge]
  | cons t ts ih =>
    simp only [WidthGuard.charge,List.length_cons]
    split <;> omega

private theorem widthFunded {d : Endpoint σ} {t : WidthGuard.Trace} {tag : Nat}
    {ack : Bool} {hs : List Header} {req : WidthGuard.InputPre σ}
    (h : FixedEntry.Checked c p hs rows) (scan : jumpdests c = labels)
    (id : FixedEntry.tag d.header = tag)
    (checked : WidthGuard.checkAs ack c p labels tag d.header.size t = true)
    (imp : WidthGuard.ImplementsFor req post d t) :
    LocalFundedFor c p req post d t.flow t.tests.length ack := by
  intro j f a b img native hit allow clean ready rep price
  simp only [WidthGuard.checkAs,WidthGuard.checkAsAt,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨m,mem,⟨⟨eq,gate⟩,widths⟩,mode⟩ := checked
  have path := WidthGuard.route h img native ready.free mem gate (hit.trans (id.trans eq.symm))
    allow widths imp.1
  dsimp only at path
  rw [ite_eq_left clean] at path
  subst labels c
  exact bounded (count:=t.tests.length) path native hit allow ready
    mode (imp.2 j f a _ rep clean) (widthsLimit _ _) price

theorem widthSchedule {ts : List WidthGuard.Trace}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyWith WidthGuard.check c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (WidthGuard.Implements pre post) (pick ds indices) ts) :
    widthRows c p pre post (pick ds indices) ts := by
  unfold widthRows
  apply certifyRows (bySize WidthGuard.check) ok scan wire bytes proofs
  intro d tag t h _ dests id checked imp
  exact widthFunded h dests id checked imp

variable {requirement : Endpoint σ → WidthGuard.InputPre σ}

def widthInputRows (c : Bytes) (p : Bucket.Plan) (requirement : Endpoint σ → WidthGuard.InputPre σ)
    (post : PostFor σ) (ds : List (Endpoint σ)) (ts : List WidthGuard.Trace) :=
  obligations (fun d t => LocalFundedFor c p (requirement d) post d t.flow t.tests.length
    (WidthGuard.acknowledges d.header)) ds ts

/-- Every row carries its own return convention and its own storage premise.
The same header validator certifies both the image and its gas schedule. -/
theorem widthInputSchedule {ts : List WidthGuard.Trace}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyHeaders WidthGuard.checkHeader c p labels
      (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (fun d => WidthGuard.ImplementsFor (requirement d) post d) (pick ds indices) ts) :
    widthInputRows c p requirement post (pick ds indices) ts := by
  unfold widthInputRows
  apply certifyRows WidthGuard.checkHeader ok scan wire bytes proofs
  intro d tag t h _ dests id checked imp
  exact widthFunded h dests id (Bool.and_eq_true_iff.mp checked).2 imp

theorem widthHeaderSchedule {ts : List WidthGuard.Trace}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyHeaders WidthGuard.checkHeader c p labels
      (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (WidthGuard.Implements pre post) (pick ds indices) ts) :
    widthRows c p pre post (pick ds indices) ts WidthGuard.acknowledges :=
  widthInputSchedule (requirement := fun _ _ => pre) ok scan wire bytes proofs

/-- Keep an explicit hole for unpriced rows so a single unsupported trace
cannot shift the following ABI indices or suppress the other estimates. -/
def widthInputEstimates {ts : List WidthGuard.Trace}
    (proof : widthInputRows c p requirement post ds ts) :=
  estimateRows (ds:=ds) (ts:=ts)
    (meaning:=fun d t => LocalFundedFor c p (requirement d) post d t.flow t.tests.length
      (WidthGuard.acknowledges d.header))
    (fun h t => some (priceLocal c p h t.flow t.tests.length (WidthGuard.acknowledges h))) proof

def flowEstimates {ts : List FrameProof.Flow} (proof : flowRows c p pre post ds ts) :=
  estimateRows (ds:=ds) (ts:=ts) (meaning:=fun d t => LocalFunded c p pre post d t 0)
    (fun h t => priceLocal c p h t 0) proof

def widthEstimates {ts : List WidthGuard.Trace} (proof : widthRows c p pre post ds ts) :=
  estimateRows (ds:=ds) (ts:=ts)
    (meaning:=fun d t => LocalFunded c p pre post d t.flow t.tests.length)
    (fun h t => priceLocal c p h t.flow t.tests.length) proof

def widthHeaderEstimates {ts : List WidthGuard.Trace}
    (proof : widthRows c p pre post ds ts WidthGuard.acknowledges) :=
  estimateRows (ds:=ds) (ts:=ts)
    (meaning:=fun d t => LocalFunded c p pre post d t.flow t.tests.length
      (WidthGuard.acknowledges d.header))
    (fun h t => priceLocal c p h t.flow t.tests.length (WidthGuard.acknowledges h)) proof

end FormalEVM.IR.Auto.Batch.Timed.Calls
