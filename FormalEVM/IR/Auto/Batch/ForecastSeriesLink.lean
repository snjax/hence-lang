import FormalEVM.IR.Auto.Batch.ForecastReceipt
import FormalEVM.IR.Auto.Batch.PairExecuted

/-! Connect a completed sequential forecast to its source history. The caller
    supplies the checked creation and execution of the same series. Each
    invocation uses the state left by the previous one. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed Coverage

def coins (b : Batch) (l : Ledger) : World.Calls.Ledger Accounts :=
  { state := { current := storage b l }
    code := fun x => if x.val ∈ b.peers then Token.code else []
    nonce := fun x => if x.val ∈ b.peers then 1 else 0 }

def beginSeries (c : Bytes) (b : Batch) (p : Timed.Plan) (l : Ledger) : State :=
  Creation.activate b.client c (state p (deploy b 0) b.args) (coins b l) {}

variable {σ : Type}

def ScalarPath (c : Bytes) (b : Batch) (p : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (ready : σ → Storage.State → Prop)
    (l : Ledger) (fs : List Invocation) (rs : List Outcome) (k : State) : Prop :=
  ∃ a z, invoke ctor (deploy b 0) (decode p.types.length (IR.Auto.Batch.encode b.args)) = .done a ∧
    Explains (Online b.client c ready) (StrictStep router ds gs slots)
      fs (beginSeries c b p l) a rs k z ∧
    Online b.client c ready k z ∧ DSL.Fixed.History ds a z

def PairPath (c : Bytes) (b : Batch) (p : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (router : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat)
    (l : Ledger) (fs : List Invocation) (rs : List Outcome) (k : State) : Prop :=
  let live := PairScope.scope (PairScope.collect ds r w fs)
  let link := PairHistory.Linked b.client (beginSeries c b p l).ledger.code c
    (PairHistory.Ready live slots pairs safe)
  ∃ a z, invoke ctor (deploy b 0) (decode p.types.length (IR.Auto.Batch.encode b.args)) = .done a ∧
    Explains link (PairHistory.ReceiptAt true router events slots pairs ds (PairHistory.groups gs r w))
      fs (beginSeries c b p l) a rs k z ∧
    link k z ∧ DSL.Fixed.History ds a z

variable {boot c : Bytes} {b : Batch} {p : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {safe : σ → Prop} {ready : σ → Storage.State → Prop}
    {pairs : σ → Nat → Nat → Nat} {r w : List Nat}
    {l : Ledger} {fs : List Invocation} {rs : List Outcome} {k : State}

theorem linkScalar (cert : Timed.Certified boot c p ctor slots safe router events ds gs ready)
    (created : Creation.run (boot ++ IR.Auto.Batch.encode b.args) (deploy b (deployment boot c p b)) =
      .created c (state p (deploy b 0) b.args) (deployment boot c p b))
    (native : World.Calls.precompile b.client = false)
    (direct : ∀ i ∈ fs, Coverage.Direct b.client i.frame)
    (ran : series fs (beginSeries c b p l) = some (rs,k)) :
    ScalarPath c b p ctor slots router ds gs ready l fs rs k := by
  -- The scalar lifetime rule already covers every address. Keep the common interface.
  have _ := native
  obtain ⟨_,_,_,a,z,start,_,_,path,last,history,_⟩ :=
    cert.lifetime (peers := coins b l) (op := {}) created direct ran
  exact ⟨a,z,start,path,last,history⟩

theorem linkPair (cert : PairCertificate boot c p ctor slots pairs safe router events ds gs r w)
    (created : Creation.run (boot ++ IR.Auto.Batch.encode b.args) (deploy b (deployment boot c p b)) =
      .created c (state p (deploy b 0) b.args) (deployment boot c p b))
    (native : World.Calls.precompile b.client = false)
    (direct : ∀ i ∈ fs, Coverage.Direct b.client i.frame)
    (scope : PairScope.check (fun k => LP.limit k.1 k.2) (PairScope.collect ds r w fs) = true)
    (ran : series fs (beginSeries c b p l) = some (rs,k)) :
    PairPath c b p ctor slots pairs safe router events ds gs r w l fs rs k := by
  obtain ⟨sep,cover⟩ := PairScope.checked scope
  obtain ⟨_,_,_,a,z,start,_,_,_,path,last,history⟩ :=
    cert.executed (peers := coins b l) (op := {}) created native direct sep cover ran
  exact ⟨a,z,start,path,last,history⟩

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
