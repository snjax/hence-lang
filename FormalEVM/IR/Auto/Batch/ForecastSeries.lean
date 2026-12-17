import FormalEVM.IR.Auto.Batch.ForecastSteps
import FormalEVM.IR.Auto.Batch.ForecastSeriesLink

/-! A closed-world forecast for a sequence of transactions. The same run
    witnesses both the exact receipts and the source-level history. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

abbrev Path := Ledger → List Invocation → List Outcome → State → Prop
variable {σ : Type} {boot c : Bytes}
    {ctor : Constructor σ} {p : Timed.Plan} {b : Batch}
    {ds : List (Endpoint σ)} {r w : List Nat} {path : Path}

def apart (ds : List (Endpoint σ)) (r w : List Nat) (fs : List Invocation) :=
  PairScope.check (fun k => LP.limit k.1 k.2) (PairScope.collect ds r w fs)

def Replay (c : Bytes) (p : Timed.Plan) (ctor : Constructor σ) (b : Batch)
    (ds : List (Endpoint σ)) (r w : List Nat) (rows : Option (List (SeriesRow σ)))
    (path : Path) (xs : List Quote) :=
  ∃ s l table ps rs k, b.start ctor = .done s ∧ prepare b.client b.certifiedTokens = some l ∧
    rows = some table ∧ projectAll b table s l b.timestamp b.requests = some ps ∧
    consistent b l (ps.map Prediction.answer) = true ∧ World.Calls.precompile b.client = false ∧
    apart ds r w (route b ps) = true ∧
    series (route b ps) (beginSeries c b p l) = some (rs,k) ∧
    Aligned b ps rs ∧
    reconcile b b.requests ps rs = some xs ∧ path l (route b ps) rs k

def replay (c : Bytes) (p : Timed.Plan) (ctor : Constructor σ) (b : Batch)
    (ds : List (Endpoint σ)) (r w : List Nat) (rows : Option (List (SeriesRow σ))) :
    Option {xs : List Quote // Replay c p ctor b ds r w rows (fun _ _ _ _ => True) xs} := do
  guard (!b.requests.isEmpty && accepts (ctor.inputs.flatMap Field.layout) b.args)
  match start : b.start ctor, seed : prepare b.client b.certifiedTokens, tbl : rows with
  | .done s, some l, some table =>
    match plan : projectAll b table s l b.timestamp b.requests with
    | none => none
    | some ps =>
      if h : consistent b l (ps.map Prediction.answer) = true ∧
          World.Calls.precompile b.client = false ∧ apart ds r w (route b ps) = true then
        match ran : series (route b ps) (beginSeries c b p l) with
        | none => none
        | some (rs,k) =>
          match agree : reconcile b b.requests ps rs with
          | none => none
          | some xs =>
            if same : aligned b ps rs = true then
              return ⟨xs,s,l,table,ps,rs,k,start,seed,tbl,plan,h.1,h.2.1,h.2.2,ran,aligned.sound same,agree,True.intro⟩
            else none
      else none
  | _, _, _ => none

def Deployed (boot c : Bytes) (p : Timed.Plan) (b : Batch) (gas : Nat) :=
  Creation.run (boot ++ IR.Auto.Batch.encode b.args) (deploy b gas) =
    .created c (state p (deploy b 0) b.args) (deployment boot c p b)

def Completed (boot c : Bytes) (p : Timed.Plan) (ctor : Constructor σ) (b : Batch)
    (ds : List (Endpoint σ)) (r w : List Nat) (rows : Option (List (SeriesRow σ)))
    (path : Path) (xs : List Quote) :=
  (∀ gas, deployment boot c p b ≤ gas → Deployed boot c p b gas) ∧
    Replay c p ctor b ds r w rows path xs

theorem complete {slots : σ → List Nat} {inv : σ → Prop}
    {rows : Option (List (SeriesRow σ))} {xs : List Quote}
    (cert : Verified boot c p ctor slots inv)
    (len : b.args.length = p.types.length) (time : b.timestamp < modulus)
    (explain : ∀ {l fs rs k}, Deployed boot c p b (deployment boot c p b) →
      World.Calls.precompile b.client = false →
      (∀ i ∈ fs, Coverage.Direct b.client i.frame) → apart ds r w fs = true →
      series fs (beginSeries c b p l) = some (rs,k) → path l fs rs k)
    (checked : Replay c p ctor b ds r w rows (fun _ _ _ _ => True) xs) :
    Completed boot c p ctor b ds r w rows path xs := by
  obtain ⟨s,l,t,ps,rs,k,start,seed,tbl,plan,ok,native,sep,ran,same,agree,_⟩ := checked
  have created : ∀ gas, deployment boot c p b ≤ gas → Deployed boot c p b gas := by
    intro gas enough
    have init : invoke ctor (deploy b gas) b.args = .done s := by
      simpa only [invoke,deploy,Nat.mod_eq_of_lt time,Batch.start] using start
    exact cert.progress (r := deploy b gas) len init rfl enough
  exact ⟨created,s,l,t,ps,rs,k,start,seed,tbl,plan,ok,native,sep,ran,same,agree,
    explain (created _ (Nat.le_refl _)) native (routed b ps) sep ran⟩

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
