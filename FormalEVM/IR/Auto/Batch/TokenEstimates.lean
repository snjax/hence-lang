import FormalEVM.IR.Auto.Batch.Funded

namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM DSL.Fixed FrameProof

/-- A row is optional: a valid local proof can call an ABI outside the token model.
    The remaining rows can still use the ordered schedule from the funding proof. -/
structure TokenEstimate where
  signature : String
  requests : List Header
  body : Nat
  frame : Nat

variable {σ α : Type} {p : Bucket.Plan} {c : Bytes}
  {pre : σ → Storage.State → Prop} {encode : σ → List Nat}

def tokenRow (price : List Header → α → Option Nat) (p : Bucket.Plan)
    (h : Header) (hs : List Header) (t : α) : Option TokenEstimate :=
  (price hs t).map fun n => ⟨h.canonical, hs, n, frameEstimate p h n⟩

/-- Tie every estimate to the checked trace for the same endpoint and the
    corresponding ordered list of external ABIs. A length mismatch is fatal. -/
def TokenRows (meaning : Endpoint σ → α → Prop) (price : List Header → α → Option Nat)
    (p : Bucket.Plan) : List (Endpoint σ) → List (List Header) → List (Option TokenEstimate) → Prop
  | [], [], [] => True
  | d::ds, hs::more, b::bs =>
    (∃ t, meaning d t ∧ tokenRow price p d.header hs t = b) ∧ TokenRows meaning price p ds more bs
  | _, _, _ => False

def tokenEstimates {ds : List (Endpoint σ)} {ts : List α}
    {meaning : Endpoint σ → α → Prop}
    (price : List Header → α → Option Nat) (p : Bucket.Plan) (groups : List (List Header))
    (proof : obligations meaning ds ts) :
    Option {bs : List (Option TokenEstimate) // TokenRows meaning price p ds groups bs} :=
  match ds, ts, groups with
  | [], [], [] => some ⟨[], True.intro⟩
  | d::ds, t::ts, hs::more => do
    let bs ← tokenEstimates (ds := ds) (ts := ts) price p more proof.2
    return ⟨tokenRow price p d.header hs t :: bs.val, ⟨⟨t, proof.1, rfl⟩, bs.property⟩⟩
  | _, _, _ => none

def tokenReadEstimates {ds : List (Endpoint σ)} {ts : List Remote.Hint}
    (hs : List Header) (proof : readRows c p pre encode ds ts) :=
  tokenEstimates (meaning := fun d (t : Remote.Hint) => ReadFunded c p pre encode d t.2)
    (fun methods t => readEstimate methods t.2) p (hs.map fun h => [h]) proof

def tokenMoveEstimates {ds : List (Endpoint σ)} {ts : List Remote.Sequence.Trace}
    (hs : List (List Header)) (proof : moveRows c p pre encode ds ts) :=
  tokenEstimates (meaning := fun d t => MoveFunded c p pre encode d t)
    moveEstimate p hs proof

end FormalEVM.IR.Auto.Batch.Timed.Calls
