import FormalEVM.IR.Auto.Batch.EstimateRows
import FormalEVM.IR.Auto.Batch.GetterGas
import FormalEVM.IR.Auto.QueryLink

/-! Calculate a price for a local computed view, including the dispatcher,
    failure paths, branches and any number of certified subroutine calls. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof

variable {σ : Type} {pre : σ → Storage.State → Prop} {slots : Query.Reads σ}
    {c : Bytes} {p : Bucket.Plan}

def queryPrice (p : Bucket.Plan) (h : Header) (t : Query.Trace) : Option GetterEstimate := do
  let body ← t.limit
  return ⟨h.canonical,body,frameEstimate p {h with view := true} body⟩

def QueryBound (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (slots : Query.Reads σ) (d : Endpoint σ) (tr : Query.Trace) : Prop :=
  ∀ (j : State) (f : World.Frame) (a : σ),
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) → ¬Gate.locked j f.owner →
    pre a (project j f.owner) →
    Query.Priced j f (Query.Agrees slots d a (Surface.message j f) (World.Pure.input f)
      (project j f.owner)) (KernelBudget.plus (some (FixedEntry.fee p f d.header)) tr.limit)

def GetterEstimate.Computed (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (slots : Query.Reads σ) (d : Endpoint σ) (b : GetterEstimate) : Prop :=
  ∃ tr, QueryBound c p pre slots d tr ∧ queryPrice p d.header tr = some b

def queryEstimates {rows : List FixedEntry.Row} {labels tags indices : List Nat}
    {ts : List Query.Trace} {ds : List (Endpoint σ)}
    (entries : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyWith Query.check c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Query.Implements pre slots) (pick ds indices) ts) :
    Option {bs : List GetterEstimate //
      obligations (GetterEstimate.Computed c p pre slots) (pick ds indices) bs} :=
  estimateRows (ds:=pick ds indices) (ts:=ts) (meaning:=QueryBound c p pre slots) (queryPrice p)
    (by
      apply certifyRows (bySize Query.check) entries scan wire bytes proofs
      intro d tag tr ok _ _ sig checked imp j f a img native hit allow free rep
      simp only [Query.check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨m,member,⟨eq,gate⟩,valid⟩ := checked
      have unlocked : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction free
      have route := dispatch ok img unlocked member gate (hit.trans (sig.trans eq.symm)) allow
      exact Query.complete native route (Query.Trace.sound img scan valid (imp j f a _ rep)))

theorem GetterEstimate.computedRuns {d : Endpoint σ} {b : GetterEstimate}
    (cert : GetterEstimate.Computed c p pre slots d b)
    {j : State} {f : World.Frame} {a : σ}
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (allow : Region.allowed d.header.size (World.Pure.input f)) (free : ¬Gate.locked j f.owner)
    (rep : pre a (project j f.owner)) :
    b.signature = d.header.canonical ∧
    ∃ cost r data t, cost ≤ b.frame ∧
      Query.Agrees slots d a (Surface.message j f) (World.Pure.input f) (project j f.owner)
        r data t ∧ ∀ gas, run j {f with gas} = Query.charge j f cost r data t gas := by
  obtain ⟨tr,checked,price⟩ := cert
  obtain ⟨cost,r,data,t,bound,post,exec⟩ := checked j f a img native hit allow free rep
  cases cap : tr.limit with
  | none => simp [queryPrice,cap] at price
  | some n =>
    simp [queryPrice,cap] at price
    subst b
    refine ⟨rfl,cost,r,data,t,?_,post,exec⟩
    apply bound
    rw [cap]
    change some (FixedEntry.fee p f d.header + n) =
      some (frameEstimate p {d.header with view := true} n)
    rw [frameEstimate_eq (h:={d.header with view := true}) hit allow]
    rfl

end FormalEVM.IR.Auto.Batch.Timed.Calls
