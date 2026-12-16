import FormalEVM.IR.Auto.Batch.MovePlan
import FormalEVM.IR.Auto.Remote.Sequence.Link

/-! Lift an inferred funding certificate from the method body to the complete
    frame. The bytes, endpoint and semantics are the same evidence used by
    Remote.link and Sequence.link. A Linked proposition alone hides this trace.
    No prediction assumes successful EVM execution or a gas price. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
open FrameProof.Remote (Point Staged payment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

/-- Exact router price at an ABI selector, independent of the rest of calldata.
    The indexed variant also accounts for its group entry and miss branch. -/
def routing (p : Bucket.Plan) (tag : Nat) :=
  if GatedBucket.indexed p then
    let ms := Bucket.group p (p.mode.index tag)
    GatedBucket.headCost p.mode (GatedBucket.absolute p) +
      ((if ms.isEmpty then 0 else 1) + Region.charge Bucket.Method.tag tag ms +
        if (Region.lookup Bucket.Method.tag tag ms).isSome then 0
        else (if ms.isEmpty then 0 else 11) + Bucket.missCost p)
  else 11 + Region.charge Bucket.Method.tag tag p.methods

/-- Start at PC 0 with this gas. This includes the lock test, selector and
    length checks, and, for a mutable endpoint, lock acquisition. The body
    estimate already includes the terminal lock release where applicable. -/
def frameCost (p : Bucket.Plan) (tag size : Nat) (isView : Bool) (body : Nat) :=
  115 + (routing p tag + (if tag % 256 = 0 then 22 else 0) + Bucket.gateCost size) +
    (if isView then 0 else 105) + body

def frameEstimate (p : Bucket.Plan) (h : Header) (body : Nat) :=
  frameCost p (FixedEntry.tag h) h.size h.view body

variable {σ : Type} {j : State} {f : World.Frame} {p : Bucket.Plan} {h : Header}
  {budget pc : Nat} {c : Bytes} {d : Endpoint σ} {pre : σ → Storage.State → Prop}
  {encode : σ → List Nat} {headers : List Header} {rows : List FixedEntry.Row}
  {labels : List Nat} {tag : Nat}

theorem frameEstimate_eq (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (allow : Region.allowed h.size (World.Pure.input f)) :
    frameEstimate p h budget = FixedEntry.fee p f h + (if h.view then 0 else 105) + budget := by
  have long : 4 ≤ (World.Pure.input f).data.length :=
    Nat.le_trans (Nat.le_add_right 4 _) allow.2
  simp only [frameEstimate,frameCost,FixedEntry.fee,FixedEntry.charge_eq,long,
    ↓reduceIte,GatedBucket.cost,Bucket.groupCost,GatedLinear.cost,hit,routing]

/-- The body starts with an empty stack and memory and the same projection
    as at frame entry. The mutable path sets the lock in transient storage. -/
theorem frameRuns {Q : Outcome → Prop}
    (path : Prefix p h pc j f) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (allow : Region.allowed h.size (World.Pure.input f))
    (lock : h.view = false → Gate.Acquire (j.ledger.code f.codeAt) pc)
    (rw : h.view = false → f.readOnly = false)
    (body : ∀ q, Point j f (!h.view) (if h.view then pc else pc+4)
        [] [] (project j f.owner) q → Staged j (!h.view) q →
        Remote.Reserve.Runs (payment j q) budget Q) :
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) (frameEstimate p h budget) Q := by
  rw [Remote.invoice path native,frameEstimate_eq hit allow]
  let start := proc f ⟨pc,[],[]⟩ j 0
  cases isView : h.view <;> simp only [isView,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] at body ⊢
  · rw [Remote.acquireBill (lock isView) (rw isView)]
    have tail := body (Gate.acquire start)
      ⟨rfl,rfl,(congrArg (·.ledger)
        (patch_project (writeTransient j f.owner 0 1) f.owner)).symm,rfl,rfl⟩
      (fun bad => by contradiction)
    exact tail.prepend.prepend.weaken (by unfold Remote.Reserve.localCost; omega)
  · have tail := body start
      ⟨rfl,rfl,(congrArg (·.ledger) (patch_project j f.owner)).symm,rfl,rfl⟩
      (fun _ => rfl)
    exact tail.prepend.weaken (by unfold Remote.Reserve.localCost; omega)

/-- Full-frame liveness for view methods and for actions using only reads.
    The same body accommodates any certified read peer and its tariff. -/
def PricedFrame (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) (tr : Remote.Trace) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {rate : Header → Nat} {methods : List Header}
    {r : DSL.Fixed.Result σ} {budget : Nat},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    Remote.Ready j f (!d.header.view) → pre a (project j f.owner) →
    FundedReads j f (!d.header.view) rate r (Remote.program d a j f) methods →
    priceSchedule rate methods tr = some budget →
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) (frameEstimate p d.header budget)
      (Returned (Remote.Agrees encode d.header (project j f.owner)) r)

/-- Full-frame liveness for view methods and for actions using only reads.
    Requires only the book at entry and a successful specification path. -/
def ReadFunded (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) (tr : Remote.Trace) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {hs methods : List Header}
    {book : Books} {peers : Peers} {keys : Keys} {r : DSL.Fixed.Result σ} {budget : Nat},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    Remote.Ready j f (!d.header.view) → pre a (project j f.owner) →
    Ready peers keys f.owner j book → j.depth + 1 ≤ 1024 →
    TokenPeer.Effects hs Token.code →
    PredictedReads hs peers keys book r (Remote.program d a j f) methods →
    readEstimate methods tr = some budget →
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) (frameEstimate p d.header budget)
      (Returned (Remote.Agrees encode d.header (project j f.owner)) r)

/-- Full-frame liveness for actions with a checked sequence of ERC-20 moves. -/
def MoveFunded (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) (tr : Remote.Sequence.Trace)
    (pricing : MovePricing := orderedMoves) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {methods : List Header}
    {book : Books} {peers : Peers} {keys : Keys} {r : DSL.Fixed.Result σ} {budget : Nat},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    Remote.Ready j f true → pre a (project j f.owner) →
    Ready peers keys f.owner j book → j.depth + 1 ≤ 1024 → f.owner.val ≠ 0 →
    PredictedMoves peers keys f.owner r book (Remote.program d a j f) methods →
    pricing.quote methods tr = some budget →
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) (frameEstimate p d.header budget)
      (Returned (Remote.Sequence.Agrees encode d.header (project j f.owner)) r)

theorem pricedFrameRuns {tr : Remote.Trace} (ok : FixedEntry.Checked c p headers rows)
    (_mem : d.header ∈ headers) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : Remote.check c p labels tag d.header.size d.header.view tr = true)
    (model : Remote.Implements pre encode d tr) : PricedFrame c p pre encode d tr := by
  simp only [Remote.check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨m,member,⟨eq,gate⟩,valid⟩ := code
  intro j f a rate methods r budget img native hit allow ready rep prediction computed
  have route := dispatch ok img ready.free member gate (hit.trans (sig.trans eq.symm)) allow
  refine frameRuns route native hit allow ?_ (fun isView => ready.writable (by simp [isView])) ?_
  · intro v
    simp only [v,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at valid
    rw [img]
    exact acquireOf valid.1
  intro q pt stage
  refine priceScheduleRuns ready prediction ?_
    (model j f a _ rep) pt stage computed
  rw [img,scan]
  split <;> rename_i isView <;> simp [isView] at valid
  · exact valid
  · exact valid.2

theorem readFrameRuns {tr : Remote.Trace} (ok : FixedEntry.Checked c p headers rows)
    (_mem : d.header ∈ headers) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : Remote.check c p labels tag d.header.size d.header.view tr = true)
    (model : Remote.Implements pre encode d tr) : ReadFunded c p pre encode d tr := by
  intro j f a hs methods book peers keys r budget img native hit allow ready rep initial depth effects prediction computed
  obtain ⟨steps,pl,cost⟩ := Option.bind_eq_some_iff.mp computed
  unfold estimate at cost
  split at cost <;> try contradiction
  cases Option.some.inj cost
  exact pricedFrameRuns ok _mem scan sig code model img native hit allow ready rep
    (prediction.funded effects initial depth) (by simp [priceSchedule,beforeRead_token,show readPlanWith FuelStep.before = readPlan from rfl,pl])

theorem moveFrameRuns {tr : Remote.Sequence.Trace} (ok : FixedEntry.Checked c p headers rows)
    (_mem : d.header ∈ headers) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (isView : d.header.view = false) (code : Remote.Sequence.check c p labels tag d.header.size tr = true)
    (model : Remote.Sequence.Implements pre encode d tr) (pricing : MovePricing := orderedMoves) :
    MoveFunded c p pre encode d tr pricing := by
  simp only [Remote.Sequence.check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨m,member,⟨⟨eq,gate⟩,lock⟩,valid⟩ := code
  intro j f a methods book peers keys r budget img native hit allow ready rep initial depth sender prediction computed
  have route := dispatch ok img ready.free member gate (hit.trans (sig.trans eq.symm)) allow
  refine frameRuns route native hit allow ?_ (fun _ => ready.writable rfl) ?_
  · rw [img]
    exact fun _ => acquireOf lock
  intro q pt _
  simp only [isView,Bool.not_false,Bool.false_eq_true,↓reduceIte] at pt
  exact runMoves ready initial depth sender prediction (by rw [img,scan]; exact valid)
    (model j f a _ rfl rep) pt (pricing.sound computed)

end FormalEVM.IR.Auto.Batch.Timed.Calls
