import Hence.IR.Auto.Batch.Funded

/-! Compute a budget table directly from the lifted paths of a Fixed client.
The recognizer is a source of candidate schedules, not evidence that a call
succeeds. The funding rule still requires replay of the same paths and a
prediction in the DSL using the initial peer states. A client may return
or revert after any successfully predicted prefix of reads. -/
namespace Hence.IR.Auto.Batch.Timed.Calls
open EVM DSL.Fixed FrameProof

/-- Resolve only a unique view in the externally certified catalog.
    Its output type must match Remote.readOK. -/
private def resolve (hs : List Header) (selector : Nat) : Option Header :=
  match hs.filter (fun h => h.view && FixedEntry.tag h == selector) with
  | [h] => if h.outputs = [.scalar .uint] then some h else none
  | _ => none

/-- Recognize the Fixed calling convention: store the right-aligned selector
in word zero, then store the arguments above it. Forget it across any unknown
write or call. All non-reverting routes must agree on their entire ordered
list of headers. readEstimate checks the associated resume modes and fees. -/
def readHeaders (hs : List Header) : Remote.Trace → Option Nat → Option (List Header)
  | .op (.next (.push _ tag)) (.op (.next .zero) (.word 0 tail)), _ =>
      readHeaders hs tail (some tag)
  | .op (.next (.push _ off)) (.word k tail), pending =>
      readHeaders hs tail (if 0 < k ∧ off = 32*k then pending else none)
  | .kernel _ _ tail, _ | .word _ tail, _ | .mstore tail, _
  | .op .mstore tail, _ | .op .hashPair tail, _ =>
      readHeaders hs tail none
  | .op _ tail, pending | .self tail, pending | .msize tail, pending
  | .boundedLoad _ tail, pending | .mload tail, pending | .calc _ _ tail, pending | .mul tail, pending
  | .shl tail, pending | .shr tail, pending => readHeaders hs tail pending
  | .branch _ .revert tail, pending | .branch _ tail .revert, pending =>
      readHeaders hs tail pending
  | .branch _ no yes, pending => do
      let left ← readHeaders hs no pending
      let right ← readHeaders hs yes pending
      guard (left = right)
      return left
  | .invoke _ _ tail, some tag | .direct _ _ tail, some tag => do
      let h ← resolve hs tag
      return h :: (← readHeaders hs tail none)
  | .reply, _ | .done, _ => some []
  | _, _ => none

structure ReadEstimate where
  signature : String
  methods : List Header
  body : Nat
  frame : Nat
  deriving DecidableEq, Repr

abbrev Pricing := List Header → Remote.Trace → Option Nat

def priceReadWith (price : Pricing) (p : Bucket.Plan) (hs : List Header) (h : Header) (hint : Remote.Hint) :
    Option ReadEstimate := do
  guard (h.view = hint.1)
  let methods ← readHeaders hs hint.2 none
  guard (!methods.isEmpty)
  let body ← price methods hint.2
  return ⟨h.canonical,methods,body,frameEstimate p h body⟩

abbrev priceRead := priceReadWith readEstimate

/-- Recompute the selectors and valid jump destinations from the inputs.
Check the actual gate, each selected path and the peer runtime. Reject
missing indices, duplicate entries, empty selections and partial tables.
Unselected endpoints are outside the scope of this numerical pass. -/
def readEstimatesWith (price : Pricing) (expected : Bytes) (valid : List Header → Bool)
    (c : Bytes) (p : Bucket.Plan) (ds : List (Endpoint σ))
    (indices : List Nat) (ts : List Remote.Hint) (peer : Bytes) (hs : List Header) :
    Option (List ReadEstimate) := do
  guard (peer = expected ∧ valid hs = true)
  guard (p.fallback = none ∧ GatedBucket.check c p true = true)
  let selected := pick ds indices
  let tags := selected.map (fun d => FixedEntry.tag d.header)
  guard (indices ≠ [] ∧ selected.length = indices.length ∧ tags.Nodup)
  guard (verifyWith Remote.validate c p (jumpdests c) selected tags ts)
  (selected.zip ts).mapM fun (d,t) => priceReadWith price p hs d.header t

abbrev readEstimates {σ : Type} :=
  @readEstimatesWith σ readEstimate Token.code TokenPeer.supports

/-- Pair each computed row with precisely the trace whose DSL replay
    produced the funding rule. No need to trust a second ordering of hints. -/
theorem readEstimatesWith_funded {σ : Type} {rows : Endpoint σ → Remote.Hint → Prop}
    {price : Pricing} {expected : Bytes} {valid : List Header → Bool}
    {c peer : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {indices : List Nat} {ts : List Remote.Hint} {hs : List Header} {bs : List ReadEstimate}
    (proofs : obligations rows (pick ds indices) ts)
    (computed : readEstimatesWith price expected valid c p ds indices ts peer hs = some bs) :
    obligations (fun d b => ∃ t : Remote.Hint, rows d t ∧
      priceReadWith price p hs d.header t = some b) (pick ds indices) bs := by
  simp only [readEstimatesWith,bind,Option.bind_eq_some_iff] at computed
  obtain ⟨_,_,_,_,_,_,_,passed,costs⟩ := computed
  clear passed
  generalize pick ds indices = xs at proofs costs ⊢
  induction xs generalizing ts bs with
  | nil =>
    simp only [List.zip_nil_left,List.mapM_nil,pure,Option.some.injEq] at costs
    subst bs
    exact True.intro
  | cons d xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.zip_cons_cons,List.mapM_cons,bind,pure,
        Option.bind_eq_some_iff,Option.some.injEq] at costs
      obtain ⟨b,row,bs,rest,rfl⟩ := costs
      exact ⟨⟨t,proofs.1,row⟩,ih proofs.2 rest⟩

theorem readEstimates_funded {σ : Type} {pre : σ → Storage.State → Prop}
    {encode : σ → List Nat} {c peer : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {indices : List Nat} {ts : List Remote.Hint} {hs : List Header} {bs : List ReadEstimate}
    (proofs : readRows c p pre encode (pick ds indices) ts)
    (computed : readEstimates c p ds indices ts peer hs = some bs) :
    obligations (fun d b => ∃ t : Remote.Hint, ReadFunded c p pre encode d t.2 ∧
      priceRead p hs d.header t = some b) (pick ds indices) bs := by
  exact readEstimatesWith_funded (rows := fun d t => ReadFunded c p pre encode d t.2)
    proofs computed

open World.Execution in
/-- Sufficiency for the reported frame gas, conditional on the same trace
    being replayed and the inferred headers matching the DSL prediction. -/
theorem ReadEstimate.runs {σ : Type} {pre : σ → Storage.State → Prop}
    {encode : σ → List Nat} {c : Bytes} {p : Bucket.Plan} {d : Endpoint σ}
    {hint : Remote.Hint} {hs : List Header} {b : ReadEstimate}
    (funded : ReadFunded c p pre encode d hint.2)
    (computed : priceRead p hs d.header hint = some b)
    {j : State} {f : World.Frame} {a : σ} {book : Books} {peers : Peers}
    {keys : Keys} {r : Disposition σ}
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (allow : Region.allowed d.header.size (World.Pure.input f))
    (ready : Remote.Ready j f (!d.header.view)) (rep : pre a (project j f.owner))
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024)
    (effects : TokenPeer.Effects hs Token.code)
    (prediction : PredictedReads hs peers keys book r (Remote.program d a j f) b.methods) :
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) (b.frame + r.padding)
      (Disposition.matchesOutcome f.owner j (Remote.Agrees encode d.header (project j f.owner)) r) r.success := by
  simp only [priceRead,priceReadWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at computed
  obtain ⟨_,_,_,_,_,_,_,actual,rfl⟩ := computed
  exact funded img native hit allow ready rep initial depth effects prediction actual

end Hence.IR.Auto.Batch.Timed.Calls
