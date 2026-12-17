import FormalEVM.IR.Auto.Batch.PairGate
import FormalEVM.IR.Auto.Batch.PairProxyTemplate
import FormalEVM.IR.Auto.ProxyGate

/- The proxy and implementation images are checked separately. The evidence
    for the lock must come from the proxy, not the DELEGATECALL target. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork.Guarded
open EVM DSL.Fixed PairProxy Proof.Account.Proxy World.Execution
variable {σ τ : Type} {d : Config} {init boot code : Bytes}
    {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {guarded : Bool}

def checkTemplate (d : Config) (wrapper : Bytes) (plan : Timed.Plan)
    (ds : List (Endpoint σ)) (ds' : List (Endpoint τ)) : Bool :=
  Timed.checked wrapper d.gatedRuntime plan && decide (wrapper.length + 32 * plan.types.length ≤ 49152) &&
    decide (Roles d) && clearABI ds && clearABI ds'

theorem template {ds' : List (Endpoint τ)}
    (earlier : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (ok : checkTemplate d init p0 ds ds' = true) :
    Timed.Verified init d.gatedRuntime p0 ctor slots (fun a => safe a ∧ pairs a = fun _ _ => 0) := by
  simp only [checkTemplate,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,earlier.installed.abi,earlier.installed.link⟩

/-- Reentrant administrative calls, reads, malformed and unknown selectors all
    meet the same gate, independently of gas, sender and call value. -/
def Blocked (host : Bytes) : Prop :=
  ∀ {j : State} {f : World.Frame}, j.ledger.code f.codeAt = host →
    World.Calls.precompile f.codeAt = false → Gate.locked j f.owner →
    World.Execution.run j f = some (Gate.refusal j f.gas)

theorem blocked (d : Config) : Blocked d.gatedRuntime := by
  intro j f loaded native busy
  exact (show Gate.Installed (j.ledger.code f.codeAt) 84 from loaded.symm ▸ d.gate).run_locked native busy

theorem protects (d : Config)
    (client : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w true) :
    Model.SafeHost (Model.ofCertificate client) d.gatedRuntime :=
  Model.safeHost (Model.verified client) d.gate (by simp [Model.ofCertificate])

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork.Guarded
