import FormalEVM.IR.Auto.Batch.GuardedUpgrade
import FormalEVM.IR.Auto.Batch.PairGate

namespace TestGuardedUpgrade
open FormalEVM IR.Auto IR.Auto.Batch ProjectReplay ProjectNetwork
open World World.Execution Proof.Account.Proxy ServiceReplay PairProxy

variable {cfg : Config} {k : State} {addr : Address}

-- A genuine gated runtime discharges the callback obligation for both
-- compact and wide proxies. Changing the ledger image invalidates it.
example {σ : Type} {m : Model σ} (cert : m.Verified)
    (policy : m.guarded = false → IR.Auto.Coverage.localRows m.gs = true) :
    m.SafeHost cfg.gatedRuntime := by
  fail_if_success
    have _ : m.SafeHost cfg.runtime := Model.safeHost cert cfg.gate policy
  exact Model.safeHost cert cfg.gate policy

-- Bind each administrative rule to its own runtime, for any amount of gas.
example (proxy : k.ledger.code addr = cfg.gatedRuntime)
    (native : Calls.precompile addr = false) (sender : Address) (op : Opening) (gas : Nat) :
    Guarded.Boundary cfg addr k (Proxy.change addr sender op gas) := by
  fail_if_success exact Proxy.boundary proxy native sender op gas
  exact Guarded.boundary proxy native sender op gas

example (proxy : k.ledger.code addr = cfg.runtime)
    (native : Calls.precompile addr = false) (sender : Address) (op : Opening) (gas : Nat) :
    Proxy.Boundary cfg addr k (Proxy.change addr sender op gas) := by
  fail_if_success exact Guarded.boundary proxy native sender op gas
  exact Proxy.boundary proxy native sender op gas

-- The extra prefix cannot be dropped from a minimally funded request.
example (j : State) (f : Frame) : adminNeed j f < gatedAdminNeed j f := by
  unfold gatedAdminNeed
  omega

end TestGuardedUpgrade
