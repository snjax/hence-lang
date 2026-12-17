import FormalEVM.IR.Auto.Batch.ProjectProxy
import FormalEVM.IR.Auto.ProxyAdmin

/-! Resume provider histories across the checked administrative branch of a
    transient-gated proxy, including unauthorized and underfunded calls. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork.Guarded
open World World.Execution Proof ServiceReplay Timed DSL.Fixed Proof.Account.Proxy
attribute [local irreducible] World.Execution.run Creation.run step

variable {init boot code : Bytes} {peers : Images} {roles : List (Nat × Address)}
    {txs : List Transaction} {σ : Type} {guarded : Bool}
    {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {i : Nat} {x : Address} {cfg : Config}

abbrev Boundary := Proxy.BoundaryAt 115 gatedAdminNeed

theorem boundary {k : State} {addr : Address}
    (proxy : k.ledger.code addr = cfg.gatedRuntime) (native : Calls.precompile addr = false)
    (sender : Address) (op : Opening) (gas : Nat) : Boundary cfg addr k (Proxy.change addr sender op gas) := by
  let i := Proxy.change addr sender op gas
  have hit : EVM.read 4 i.frame.data = selector :=
    show EVM.read 4 [0xd5,0x5e,0xc6,0x97] = selector by decide +kernel
  have ran := gatedAdminRun (d := cfg) (j := i.credit k) (f := i.frame) native
    (by rw [i.images]; exact proxy) rfl hit
  exact Proxy.boundaryAt ran (gated_activate_iff cfg _ _ hit)

def via (d : Config) (txs : List Transaction) (x : Address) (boot code : Bytes)
    (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool := true) : Audit :=
  Proxy.viaAt 115 gatedAdminNeed d txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded

theorem viaRule
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (localProof : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (safeImage : guarded = false → Unlocked.image code = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (hit : ((init,cfg.gatedRuntime)::peers)[i]? = some (boot,code)) (mem : (i,x) ∈ roles)
    (active : Bootstrap.starts i x txs = true) :
    Applies init cfg.gatedRuntime peers roles txs
      (via cfg txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded) := by
  exact Proxy.viaRuleAt (cfg := cfg) (charge := 115) (need := gatedAdminNeed) boundary
    cert localProof safeImage quiet hit mem active

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork.Guarded
