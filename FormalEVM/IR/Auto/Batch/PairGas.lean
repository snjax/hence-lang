import FormalEVM.IR.Auto.Batch.PairQuery
import FormalEVM.IR.Auto.Batch.GetterGas
import FormalEVM.IR.Auto.Batch.EstimateRows

/-! Gas for paired getters. The same checked memory trace supplies the
physical receipt and the charge. Agreement with the DSL is conditional only
on the accessed cell and its value fitting the ABI, as in PairQuery.report. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof Surface

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ds : List (Endpoint σ)} {ts : List Emit}

def pairPrice (p : Bucket.Plan) (h : Header) (ops : Emit) : GetterEstimate :=
  let body := PairQuery.limit ops
  ⟨h.canonical,body,frameEstimate p {h with view := true} body⟩

def PairValid (c : Bytes) (p : Bucket.Plan) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) (ops : Emit) : Prop :=
  ∀ (j : State) (f : World.Frame) (a : σ),
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) → ¬Gate.locked j f.owner →
    ∃ rev data t, PairQuery.report pairs d a (message j f) (World.Pure.input f)
      (project j f.owner) rev data t ∧ Gate.Tariff j f (pairPrice p d.header ops).frame rev data t

def pairEstimates (pairs : σ → Nat → Nat → Nat)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyHeaders Accounts.PairRead.check c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (PairQuery.matchesSource pairs) (pick ds indices) ts) :=
  estimateRows (meaning := PairValid c p pairs) (ds := pick ds indices) (ts := ts)
    (fun h ops => some (pairPrice p h ops)) (by
      apply certifyRows Accounts.PairRead.check ok scan wire bytes proofs
      intro d tag ops h _ _ id checked source j f a img native hit allow free
      obtain ⟨m,mem,tagged,gate,priced⟩ := PairQuery.checkedBody scan h id checked source
      have path := enter h mem gate (hit.trans tagged.symm) allow (context j f) (project j f.owner)
      obtain ⟨rev,data,t,agree,done⟩ := priced a _ (message j f) _ _ path
      have unlocked : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction free
      obtain ⟨cost,need,price,bound,run⟩ :=
        (GatedBucket.installed h.router).tariff img native unlocked done
      refine ⟨rev,data,t,agree,cost,need,price,?_,run⟩
      change need ≤ frameEstimate p {d.header with view := true} (PairQuery.limit ops)
      rw [frameEstimate_eq (h := {d.header with view := true}) hit allow]
      change need ≤ 115 + entryCost p d.header (World.Pure.input f) + 0 + PairQuery.limit ops
      omega)

end FormalEVM.IR.Auto.Batch.Timed.Calls
