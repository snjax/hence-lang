import FormalEVM.Market.GetterReplay
import FormalEVM.Exchange.Frame

/-! Attach any linked local update to the inherited contract. The generated
    continuation must account for storage, logs, rollback, and static calls. -/
namespace FormalEVM.Market.UpdateReplay
open EVM IR IR.Auto.ServiceReplay Exchange
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

def methods : List Method := [.approve, .transfer, .transferFrom, .setup]

def Body (m : Method) (r : Decoder) (c : Bytes) :=
  ∀ (i : Input) (e : Storage.Env) (st : Storage.State) (live : LP.Scope) (s : DSL.State)
    {origin : Frame}, Decodes m i → e.caller < 2^160 → Uses live e i m → LP.Separate live →
    Represents live st s → DSL.Exchange.Valid s →
    ReachedFrom origin c i e st 512 ⟨r.finish,stack m i,[]⟩ st →
    VerifiedFrom origin c live e i m st s

structure Certificate (raw : List Nat) (c : Bytes) (q : Bucket.Plan) (ts : Targets)
    (receiver : Nat) (hs : List Header) (rs : List Decoder) : Prop where
  decoding : Decoding raw DSL.Exchange.Full.imports c q ts receiver hs rs
  parsed : GetterReplay.source methods raw = true
  bounded : GatedBucket.bounded q 12 = true
  paths : ∀ m ∈ methods, ∃ r ∈ rs, GetterReplay.entry c q ts m r = true ∧
    GetterReplay.Prefix m r c ∧ Body m r c

open World.Execution in
theorem Certificate.run {raw c q ts receiver hs rs}
    (a : Certificate raw c q ts receiver hs rs) {m : Method} (member : m ∈ methods)
    {j : World.Execution.State} {f : World.Frame}
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (ok : Decodes m (World.Pure.input f))
    {live : LP.Scope} {s : DSL.State} (rep : Represents live (project j f.owner) s)
    (valid : DSL.Exchange.Valid s) (sep : LP.Separate live)
    (uses : Uses live (context j f) (World.Pure.input f) m) :
    ∃ out t, (∀ o u, admits s (context j f) (World.Pure.input f) m o u ↔ (o,u) = (out,t)) ∧
      LocalEffectAt 115 live j f m s (out,t) := by
  obtain ⟨r,_,h,pre,body⟩ := a.paths m member
  have reached := GetterReplay.arrive a.decoding a.parsed member h pre (context j f) (project j f.owner) ok
  have gate := a.decoding.admission.router.checked
  have bound := GatedBucket.cost_bound gate a.bounded (World.Pure.input f)
  obtain ⟨out,t,spec,execution⟩ := body _ _ _ _ _ ok f.sender.isLt uses sep rep valid
    (reached.relax (by unfold Bucket.gateCost; split <;> omega))
  have installed := GatedBucket.installed gate
  refine ⟨out,t,spec,?_⟩
  generalize (out,t) = result at *
  cases execution with
  | success fits v clean next logs done =>
    exact .success fits v clean next logs (installed.receipt img native free done)
  | failure done => exact .failure (installed.receipt img native free done)
  | staticViolation ro done => exact .staticViolation ro (installed.exception img native free done)

end FormalEVM.Market.UpdateReplay
