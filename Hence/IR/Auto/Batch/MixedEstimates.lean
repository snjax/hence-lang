import Hence.IR.Auto.Batch.LeafMoves
import Hence.IR.Auto.Batch.MoveEstimates

/-! End-to-end estimates for a client using ordinary tokens and one
    certified leaf. Both the price and proof consume exactly the trace
    checked against the client and its source endpoint. -/
namespace Hence.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof

variable {Scope σ : Type} {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
  {c : Bytes} {p : Bucket.Plan} {peer : ReadPeer Scope}

def ReadPeer.cost (peer : ReadPeer Scope) (tr : Remote.Sequence.Trace) :=
  MoveTree.priceBy peer.reader peer.writer (MoveTree.levels tr) tr

def ReadPeer.price (peer : ReadPeer Scope) (p : Bucket.Plan) (h : Header)
    (tr : Remote.Sequence.Trace) : Option MoveEstimate := do
  let n ← peer.cost tr
  return ⟨h.canonical,n,frameEstimate p h n⟩

def MixedFunded (peer : ReadPeer Scope) (c : Bytes) (p : Bucket.Plan)
    (pre : σ → Storage.State → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (tr : Remote.Sequence.Trace) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {methods : List Header}
    {r : Disposition σ} {budget : Nat},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    Remote.Ready j f true → pre a (project j f.owner) →
    FundedCalls f (fun _ => peer.reader) peer.writer r j (Remote.program d a j f) methods →
    peer.cost tr = some budget →
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) (frameEstimate p d.header budget)
      (Disposition.matchesOutcome f.owner j (Remote.Sequence.Agrees encode d.header (project j f.owner)) r) r.success

theorem mixedSchedule {rows : List FixedEntry.Row} {labels tags indices : List Nat}
    {ts : List Remote.Sequence.Trace} {ds : List (Endpoint σ)}
    (peer : ReadPeer Scope)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyWith Remote.Sequence.check c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Remote.Sequence.Semantics pre encode) (pick ds indices) ts) :
    obligations (MixedFunded peer c p pre encode) (pick ds indices) ts := by
  apply certifyRows (bySize Remote.Sequence.check) ok scan wire bytes proofs
  intro d tag tr h _ _ sig checked imp
  simp only [Remote.Sequence.check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨m,member,⟨⟨eq,gate⟩,lock⟩,valid⟩ := checked
  intro j f a methods r budget img native hit allow ready rep prediction computed
  have route := dispatch h img ready.free member gate (hit.trans (sig.trans eq.symm)) allow
  refine frameRuns route native hit allow ?_ (fun _ => ready.writable rfl) ?_
  · rw [img]
    exact fun _ => acquireOf lock
  intro q pt _
  simp only [imp.1,Bool.not_false,Bool.false_eq_true,↓reduceIte] at pt
  exact runCalls ready prediction (by rw [img,scan]; exact valid)
    (imp.2 j f a _ rfl rep) pt (MoveTree.coversBy (fun _ => Nat.le_refl _) computed methods)

def MoveEstimate.MixedChecked (peer : ReadPeer Scope) (c : Bytes) (p : Bucket.Plan)
    (pre : σ → Storage.State → Prop) (encode : σ → List Nat) (d : Endpoint σ) (b : MoveEstimate) :=
  ∃ tr, MixedFunded peer c p pre encode d tr ∧ peer.price p d.header tr = some b

def mixedEstimates {ds : List (Endpoint σ)} {ts : List Remote.Sequence.Trace}
    (proof : obligations (MixedFunded peer c p pre encode) ds ts) :
    Option {bs : List MoveEstimate //
      obligations (MoveEstimate.MixedChecked peer c p pre encode) ds bs} :=
  estimateRows (ds:=ds) (ts:=ts) (meaning:=MixedFunded peer c p pre encode) (peer.price p) proof

/-- The frame budget covers a predicted client return or rejection.
    Every call made before the terminal must be enabled in its peer DSL. -/
theorem MoveEstimate.mixedRuns {d : Endpoint σ} {b : MoveEstimate}
    (certificate : MoveEstimate.MixedChecked peer c p pre encode d b)
    {j : State} {f : World.Frame} {a : σ} {book : Books} {mix : Mixed peer}
    {s : DSL.State} {r : Disposition σ} {methods : List Header}
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (allow : Region.allowed d.header.size (World.Pure.input f))
    (ready : Remote.Ready j f true) (rep : pre a (project j f.owner))
    (initial : mix.Ready f.owner j book s) (depth : j.depth + 1 ≤ 1024)
    (sender : f.owner.val ≠ 0)
    (prediction : mix.Predict f.owner r book s (Remote.program d a j f) methods) :
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) b.frame
      (Disposition.matchesOutcome f.owner j (Remote.Sequence.Agrees encode d.header (project j f.owner)) r) r.success := by
  obtain ⟨tr,funded,eq⟩ := certificate
  simp only [ReadPeer.price,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨n,ok,rfl⟩ := eq
  exact funded img native hit allow ready rep (prediction.funded initial depth sender) ok

end Hence.IR.Auto.Batch.Timed.Calls
