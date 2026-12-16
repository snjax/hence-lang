import FormalEVM.IR.Auto.Batch.Funded

/-! Branch-sensitive gas certificates for sequences. A table can only be
built from the very traces whose byte checks and DSL proofs were replayed.
The successful prediction decides which calls occur, including the case
where a branch skips every transfer. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof

structure MoveEstimate where
  signature : String
  body : Nat
  frame : Nat
  deriving DecidableEq, Repr

def priceMove (p : Bucket.Plan) (h : Header) (tr : Remote.Sequence.Trace) :
    Option MoveEstimate := do
  let n ← moveTreeEstimate tr
  return ⟨h.canonical,n,frameEstimate p h n⟩

variable {σ : Type} {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
  {c : Bytes} {p : Bucket.Plan}

def MoveEstimate.Checked (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (encode : σ → List Nat) (d : Endpoint σ) (b : MoveEstimate) :=
  ∃ tr, MoveFunded c p pre encode d tr optionalMoves ∧ priceMove p d.header tr = some b

/-- A table retains both the generator's exact trace and the corresponding
    proof. The two lists must match, and every trace must have a price. -/
def estimateRows {ds : List (Endpoint σ)} {ts : List Remote.Sequence.Trace}
    {meaning : Endpoint σ → Remote.Sequence.Trace → Prop}
    (price : Header → Remote.Sequence.Trace → Option MoveEstimate)
    (proof : obligations meaning ds ts) :
    Option {bs : List MoveEstimate // obligations (fun d b => ∃ tr, meaning d tr ∧
      price d.header tr = some b) ds bs} :=
  match ds, ts with
  | [], [] => some ⟨[],True.intro⟩
  | d::rest, tr::tail =>
    match eq : price d.header tr, estimateRows (ds:=rest) (ts:=tail) price proof.2 with
    | some b, some bs => some ⟨b::bs.val,⟨⟨tr,proof.1,eq⟩,bs.property⟩⟩
    | _, _ => none
  | _, _ => none

def moveEstimates {ds : List (Endpoint σ)} {ts : List Remote.Sequence.Trace}
    (proof : moveRows c p pre encode ds ts optionalMoves) :
    Option {bs : List MoveEstimate // obligations (MoveEstimate.Checked c p pre encode) ds bs} :=
  estimateRows (ds:=ds) (ts:=ts) (meaning:=fun d tr =>
    MoveFunded c p pre encode d tr optionalMoves) (priceMove p) proof

theorem MoveEstimate.runs {d : Endpoint σ} {b : MoveEstimate}
    (certificate : MoveEstimate.Checked c p pre encode d b)
    {j : State} {f : World.Frame} {a : σ} {book : Books} {peers : Peers}
    {keys : Keys} {r : DSL.Fixed.Result σ} {methods : List Header}
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (allow : Region.allowed d.header.size (World.Pure.input f))
    (ready : Remote.Ready j f true) (rep : pre a (project j f.owner))
    (initial : Ready peers keys f.owner j book) (depth : j.depth + 1 ≤ 1024)
    (sender : f.owner.val ≠ 0)
    (prediction : PredictedMoves peers keys f.owner r book (Remote.program d a j f) methods) :
    Remote.Reserve.Runs (fun gas => World.Execution.run j {f with gas}) b.frame
      (Returned (Remote.Sequence.Agrees encode d.header (project j f.owner)) r) := by
  obtain ⟨tr,funded,eq⟩ := certificate
  simp only [priceMove,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨n,ok,rfl⟩ := eq
  exact funded img native hit allow ready rep initial depth sender prediction ok

end FormalEVM.IR.Auto.Batch.Timed.Calls
