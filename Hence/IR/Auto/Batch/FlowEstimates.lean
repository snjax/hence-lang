import Hence.IR.Auto.FlowBound
import Hence.IR.Auto.Batch.MoveEstimates
import Hence.IR.Auto.Narrow

/-! Local, guarded actions. Unlike an external-call estimate this threshold
also bounds failing DSL outcomes. Under an open lock and a writable frame
this includes rejection by the input width checks before the first write. -/
namespace Hence.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-- Actions can acquire, probe or begin with a forced write. The common
ceiling reserves the full guard price and covers the selected reply or denial.
The checked trace certifies which exit is valid for the selected prefix. -/
private def priceAt (c : Bytes) (p : Bucket.Plan) (h : Header) (tr : FrameProof.Flow) (bytes fee : Nat)
    (ack : Bool := false) :
    Option MoveEstimate :=
  if h.view = false ∧ (p.methods.all fun m => decide (m.tag ≠ FixedEntry.tag h) ||
      FrameProof.guards c (Bucket.body m.pc h.size + bytes) ||
      Region.sees c (Bucket.body m.pc h.size + bytes) [.op 95,.op 95,.op 93] ||
      (tr.forcesWrite && tr.check c (jumpdests c) false ack (Bucket.body m.pc h.size + bytes))) = true then
    tr.localLimit.map fun cost =>
      let body := cost + exitCap ack + fee
      ⟨h.canonical,body,frameEstimate p h body⟩
  else none

def priceWidths (c : Bytes) (p : Bucket.Plan) (h : Header) (tr : FrameProof.Flow)
    (checks : List WidthGuard.Test) (ack : Bool := false) : Option MoveEstimate :=
  priceAt c p h tr (WidthGuard.size checks) (WidthGuard.cap checks) ack

/-- Compatibility helper for callers using only separate width checks. -/
def priceLocal (c : Bytes) (p : Bucket.Plan) (h : Header) (tr : FrameProof.Flow)
    (count : Nat) (ack : Bool := false) : Option MoveEstimate :=
  priceAt c p h tr (9*count) (25*count) ack

variable {σ : Type} {pre : σ → Storage.State → Prop} {post : PostFor σ}
    {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ds : List (Endpoint σ)}

/-- The required storage cells may depend on the caller and on calldata.
Only the cells used in this invocation need to represent the DSL state.
The row includes the verified width tests. If one fails, the frame must
revert without a state change. An unguarded trace uses its ordinary post. -/
def LocalFundedFor (c : Bytes) (p : Bucket.Plan) (pre : WidthGuard.InputPre σ)
    (post : PostFor σ) (d : Endpoint σ) (tr : FrameProof.Flow) (checks : List WidthGuard.Test)
    (ack : Bool := false) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {b : MoveEstimate},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    Remote.Ready j f true → pre f a (project j f.owner) →
    priceWidths c p d.header tr checks ack = some b →
    BoundedReceipt j f
      (if checks.all (·.clean (World.Pure.input f)) then
        post d a (Surface.message j f) (World.Pure.input f) (project j f.owner)
       else fun rev t => rev = true ∧ t = project j f.owner) b.frame ack

def LocalFunded (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (post : PostFor σ) (d : Endpoint σ) (tr : FrameProof.Flow) (checks : List WidthGuard.Test) (ack : Bool := false) :=
  LocalFundedFor c p (fun _ => pre) post d tr checks ack

private theorem bounded {j : State} {f : World.Frame} {m : Bucket.Method}
    {tr : FrameProof.Flow} {ack : Bool} {extra : Nat} {checks : List WidthGuard.Test} {h : Header} {Q : LocalPost} {b : MoveEstimate}
    (path : Prefix p h (Bucket.body m.pc h.size + WidthGuard.size checks) j f extra)
    (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (allow : Region.allowed h.size (World.Pure.input f)) (ready : Remote.Ready j f true)
    (mode : tr.guarded (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt))
      ack (Bucket.body m.pc h.size + WidthGuard.size checks) = true)
    (model : FrameProof.Models j f Q tr [] (project j f.owner))
    (charge : extra ≤ WidthGuard.cap checks)
    (price : priceWidths (j.ledger.code f.codeAt) p h tr checks ack = some b) :
    BoundedReceipt j f Q b.frame ack := by
  unfold priceWidths priceAt at price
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
  obligations (fun d t => LocalFunded c p pre post d t []) ds ts

theorem flowSchedule {ts : List FrameProof.Flow}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : FrameProof.verify c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (ImplementsPost pre post) (pick ds indices) ts) :
    flowRows c p pre post (pick ds indices) ts := by
  unfold flowRows
  apply certifyRows (bySize FrameProof.check) ok scan wire bytes proofs
  intro d tag t h _ _ id checked imp j f a b img native hit allow ready rep price
  simp only [bySize,FrameProof.check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨m,mem,⟨eq,gate⟩,mode⟩ := checked
  have path := dispatch h img ready.free mem gate (hit.trans (id.trans eq.symm)) allow
  subst labels c
  exact bounded (extra:=0) (checks:=[]) path native hit allow ready
    mode (imp j f a _ rep) (by decide) price

def widthRows (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop) (post : PostFor σ)
    (ds : List (Endpoint σ)) (ts : List WidthGuard.Trace)
    (ack : Header → Bool := fun _ => false) :=
  obligations (fun d t => LocalFunded c p pre post d t.flow t.tests (ack d.header)) ds ts

private theorem rejectLimit {j : State} {f : World.Frame}
    {tr : FrameProof.Flow} {ack : Bool} {checks : List WidthGuard.Test} {h : Header} {b : MoveEstimate}
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (allow : Region.allowed h.size (World.Pure.input f))
    (price : priceWidths (j.ledger.code f.codeAt) p h tr checks ack = some b) :
    FixedEntry.fee p f h + WidthGuard.charge (World.Pure.input f) checks + 5 ≤ b.frame := by
  unfold priceWidths priceAt at price
  split at price <;> try contradiction
  rename_i enabled
  obtain ⟨gas,cost,rfl⟩ := Option.map_eq_some_iff.mp price
  have := WidthGuard.charge_le (World.Pure.input f) checks
  simp only [frameEstimate_eq hit allow,enabled.1,Bool.false_eq_true,↓reduceIte]
  omega

theorem widthFunded {d : Endpoint σ} {t : WidthGuard.Trace} {tag : Nat}
    {ack : Bool} {hs : List Header} {req : WidthGuard.InputPre σ}
    (h : FixedEntry.Checked c p hs rows) (scan : jumpdests c = labels)
    (id : FixedEntry.tag d.header = tag)
    (checked : WidthGuard.checkAs ack c p labels tag d.header.size t = true)
    (imp : WidthGuard.ImplementsFor req post d t) :
    LocalFundedFor c p req post d t.flow t.tests ack := by
  intro j f a b img native hit allow ready rep price
  simp only [WidthGuard.checkAs,WidthGuard.checkAsAt,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨m,mem,⟨⟨eq,gate⟩,widths⟩,mode⟩ := checked
  have path := fun gas => WidthGuard.route (f:={f with gas}) h img native ready.free mem gate
    (hit.trans (id.trans eq.symm)) allow widths imp.1
  dsimp only at path
  subst labels c
  rw [imp.1]
  split
  next clean =>
    have entry := path f.gas
    rw [ite_eq_left clean] at entry
    exact bounded (checks:=t.tests) entry native hit allow ready
      mode (imp.2 j f a _ rep clean) (WidthGuard.charge_le _ _) price
  next dirty =>
    have bound := rejectLimit (j:=j) hit allow price
    refine ⟨_,_,true,project j f.owner,Nat.le_refl _,bound,⟨rfl,rfl⟩,?_⟩
    intro gas
    have denied := path gas
    have bad : ¬ WidthGuard.accepted d.header (World.Pure.input {f with gas}) = true := dirty
    rw [ite_eq_right bad] at denied
    rw [denied,patch_project,result,WidthGuard.refused]
    rw [apply_ite some]
    rfl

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
  obligations (fun d t => LocalFundedFor c p (requirement d) post d t.flow t.tests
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
    (meaning:=fun d t => LocalFundedFor c p (requirement d) post d t.flow t.tests
      (WidthGuard.acknowledges d.header))
    (fun h t => some (priceWidths c p h t.flow t.tests (WidthGuard.acknowledges h))) proof

def flowEstimates {ts : List FrameProof.Flow} (proof : flowRows c p pre post ds ts) :=
  estimateRows (ds:=ds) (ts:=ts) (meaning:=fun d t => LocalFunded c p pre post d t [])
    (fun h t => priceWidths c p h t []) proof

def widthEstimates {ts : List WidthGuard.Trace} (proof : widthRows c p pre post ds ts) :=
  estimateRows (ds:=ds) (ts:=ts)
    (meaning:=fun d t => LocalFunded c p pre post d t.flow t.tests)
    (fun h t => priceWidths c p h t.flow t.tests) proof

def widthHeaderEstimates {ts : List WidthGuard.Trace}
    (proof : widthRows c p pre post ds ts WidthGuard.acknowledges) :=
  estimateRows (ds:=ds) (ts:=ts)
    (meaning:=fun d t => LocalFunded c p pre post d t.flow t.tests
      (WidthGuard.acknowledges d.header))
    (fun h t => priceWidths c p h t.flow t.tests (WidthGuard.acknowledges h)) proof

end Hence.IR.Auto.Batch.Timed.Calls
