import FormalEVM.IR.Auto.Batch.FrameCost
import FormalEVM.IR.Auto.ActionTable

/-! A row is a gas certificate for every allowed invocation of this getter.
    This includes out-of-range array indices, whose outcome must be a revert.
    The slot representation and the proofs of semantics and byte coverage
    come from the ordinary read checker. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof Surface
set_option maxHeartbeats 1200000

structure GetterEstimate where
  signature : String
  body : Nat
  frame : Nat
  deriving Repr, DecidableEq

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header}
  {layout rs : List (FieldRead σ)} {labels tags : List Nat} {ts : List WP.Trace}
  {rows : List FixedEntry.Row}

def getterPrice (p : Bucket.Plan) (r : FieldRead σ) (tr : WP.Trace) : GetterEstimate :=
  let h := r.endpoint.header
  ⟨h.canonical,tr.maxGas,frameEstimate p {h with view := true} tr.maxGas⟩

def GetterEstimate.Valid (c : Bytes) (layout : List (FieldRead σ)) (d : Endpoint σ)
    (b : GetterEstimate) : Prop :=
  b.signature = d.header.canonical ∧ ∀ (j : State) (f : World.Frame) (a : σ),
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) → ¬Gate.locked j f.owner →
    Represents layout a (project j f.owner) →
    ∃ rev data t, Surface.Agrees d a (message j f) (World.Pure.input f) (project j f.owner)
       rev data t ∧ Gate.Tariff j f b.frame rev data t

private theorem getterRows (entries : FixedEntry.Checked c p hs rows) (scan : jumpdests c = labels)
    (bytes : Surface.check c p labels rs tags ts = true) (lifted : Surface.semantics rs ts)
    (member : rs ⊆ layout) (wire : rs.map (fun r => FixedEntry.tag r.endpoint.header) = tags) :
    obligations (GetterEstimate.Valid c layout) (rs.map FieldRead.endpoint)
      (List.zipWith (getterPrice p) rs ts) := by
  subst tags
  induction rs generalizing ts with
  | nil => exact True.intro
  | cons r rs ih =>
    cases ts with
    | nil => contradiction
    | cons tr ts =>
      simp only [List.map_cons,Surface.check,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at bytes
      obtain ⟨⟨m,mem,⟨tag,gate⟩,trace⟩,rest⟩ := bytes
      refine ⟨⟨rfl,?_⟩,ih (bytes := rest) lifted.2 (fun _ h => member (List.mem_cons_of_mem _ h))⟩
      intro j f a img native hit allow free rep
      have path := enter entries mem gate (hit.trans tag.symm) allow (context j f) (project j f.owner)
      have post := Surface.agrees (i:=World.Pure.input f) (ctx:=message j f)
        (member List.mem_cons_self) rep
      obtain ⟨b,le,rev,data,t,agree,done⟩ :=
        WP.Trace.priced scan trace path (lifted.1 _ _ _ _ _ post)
      have unlocked : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction free
      obtain ⟨cost,need,price,bound,run⟩ :=
        (GatedBucket.installed entries.router).tariff img native unlocked done
      refine ⟨rev,data,t,agree,cost,need,price,?_,run⟩
      change need ≤ frameEstimate p { r.endpoint.header with view := true } tr.maxGas
      rw [frameEstimate_eq (h:={r.endpoint.header with view := true}) hit allow]
      change need ≤ 115 + entryCost p r.endpoint.header (World.Pure.input f) + 0 + tr.maxGas
      omega

def getterEstimates (ds : List (Endpoint σ)) (indices : List Nat)
    (entries : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (bytes : Surface.check c p labels layout (pick tags indices) ts = true)
    (lifted : Surface.semantics layout ts)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (binding : layout.map FieldRead.endpoint = pick ds indices) :
    {bs : List GetterEstimate // obligations (GetterEstimate.Valid c layout) (pick ds indices) bs} :=
  ⟨List.zipWith (getterPrice p) layout ts, by
    rw [← binding]
    apply getterRows entries scan bytes lifted (fun _ h => h)
    change layout.map ((fun d => FixedEntry.tag d.header) ∘ FieldRead.endpoint) = _
    rw [← List.map_map,binding,← wire,pick_map]⟩

end FormalEVM.IR.Auto.Batch.Timed.Calls
