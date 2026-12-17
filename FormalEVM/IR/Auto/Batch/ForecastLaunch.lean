import FormalEVM.IR.Auto.Batch.ForecastBatch
import FormalEVM.IR.Auto.Batch.Meaning

/-! Both prices come from the same program. The constructor certificate
    establishes the source invariant and the word bounds once. Subsequent
    calls only require that the client storage still matches those slots. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {σ : Type} {init c : Bytes} {inv safe : σ → Prop}
    {p : Timed.Plan} {ctor : Constructor σ} {encode : σ → List Nat} {b : Batch}

def deploy (b : Batch) (gas : Nat) : Creation.Request :=
  ⟨⟨b.timestamp % modulus, Nat.mod_lt _ (by decide)⟩, b.creator,b.client,0,gas,[]⟩

def deployment (init c : Bytes) (p : Timed.Plan) (b : Batch) :=
  required init c p b.args (deploy b 0)

/-- Universal in the available gas. The quoted price includes the transaction
    intrinsic and runtime deposit, using a fresh address and empty access list. -/
def Installed (init c : Bytes) (p : Timed.Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (b : Batch) (out : List Answer) :=
  ∃ s l, b.start ctor = .done s ∧ prepare b.client b.certifiedTokens = some l ∧
    Exact (encode s) (state p (deploy b 0) b.args) ∧
    (∀ gas, deployment init c p b ≤ gas →
      Creation.run (init ++ IR.Auto.Batch.encode b.args) (deploy b gas) =
        .created c (state p (deploy b 0) b.args) (deployment init c p b)) ∧
    All (Guarantee c (Fits encode) b s l) b.requests out

theorem launch (cert : Verified init c p ctor encode inv)
    (narrow : ∀ a, inv a → safe a) (width : ∀ a, (encode a).length ≤ modulus)
    (len : b.args.length = p.types.length) (time : b.timestamp < modulus)
    {out : List Answer}
    (calls : Proven c (Eventful.Ready (fun a => Words encode a ∧ safe a) encode) ctor b out) :
    Installed init c p ctor encode b out := by
  obtain ⟨s,l,start,seed,all⟩ := calls
  have ok : invoke ctor (deploy b 0) b.args = .done s := by
    simpa only [invoke,deploy,Nat.mod_eq_of_lt time,Batch.start] using start
  have link := cert.link (deploy b 0) b.args len
  split at link
  case isFalse => rw [ok] at link; contradiction
  obtain ⟨s',hit,exactState,valid,invS⟩ := link
  rw [ok] at hit
  cases hit
  refine ⟨s,l,start,seed,exactState, fun gas enough =>
    cert.progress (r := deploy b gas) len ok rfl enough, ?_⟩
  have bounds := (Exact.fits (a := s) exactState).words valid (width s)
  suffices ∀ qs os, All (Guarantee c (Eventful.Ready (fun a => Words encode a ∧ safe a) encode)
      b s l) qs os → All (Guarantee c (Fits encode) b s l) qs os from this _ _ all
  intro qs
  induction qs with
  | nil => intro os; cases os <;> exact id
  | cons q qs ih =>
    intro os h
    cases os with
    | nil => exact h
    | cons o os =>
      obtain ⟨⟨hdr,name,hit,allow,sep,run⟩,tail⟩ := h
      refine ⟨⟨hdr,name,hit,allow,sep,?_⟩,ih os tail⟩
      intro j f atClient input msg image native ready rep peers depth
      exact run j f atClient input msg image native ready ⟨rep,bounds,narrow _ invS⟩ peers depth

end FormalEVM.IR.Auto.Batch.Timed.Calls.Forecast
