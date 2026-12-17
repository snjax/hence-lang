import FormalEVM.IR.Auto.Batch.ProjectProviders
import FormalEVM.IR.Auto.Batch.ProjectTemplate
import FormalEVM.IR.Auto.Batch.PairProxyTemplate

/-! Provider histories across an actual call to upgrade(). The implementation
    may use external CALLs. Only the provider needs to be a local leaf.
    This does not identify a delegated implementation with a direct client. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork.Proxy
open World World.Execution Proof ServiceReplay Timed DSL.Fixed Proof.Account.Proxy
attribute [local irreducible] World.Execution.run Creation.run step
set_option maxRecDepth 6000

variable {init boot code : Bytes} {peers : Images} {roles : List (Nat × Address)}
    {txs : List Transaction} {σ τ : Type} {guarded : Bool}
    {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {i : Nat} {x : Address} {cfg : Config}

theorem template {ds' : List (Endpoint τ)}
    (earlier : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (ok : PairProxy.checkTemplate cfg init p0 ds ds' = true) :
    Timed.Verified init cfg.runtime p0 ctor slots (fun a => safe a ∧ pairs a = fun _ _ => 0) := by
  simp only [PairProxy.checkTemplate,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,earlier.installed.abi,earlier.installed.link⟩

def change (addr sender : Address) (op : Opening) (gas : Nat) : ServiceReplay.Request :=
  {frame := ⟨addr,addr,sender,0,[0xd5,0x5e,0xc6,0x97],gas,false⟩, opening := some op}

/-- The two proxy entry points share the same administrative branch.
    The charged prefix must agree with the exact EVM execution and access
    threshold proved by the selected runtime. -/
def BoundaryAt (charge : Nat) (need : State → Frame → Nat) (cfg : Config)
    (addr : Address) (k : State) (i : ServiceReplay.Request) : Prop :=
  let o := adminReceipt cfg (i.credit k) {i.frame with gas := i.frame.gas - charge}
  let start := i.settle k o
  driveJournal k [i] = some ([i.record k o],start) ∧ o.observed = [] ∧
    (o.exit.success = true ↔ MayUpgrade cfg i.frame ∧ need (i.credit k) i.frame ≤ i.frame.gas) ∧
    start.ledger.code = k.ledger.code ∧
    (∀ y, y ≠ addr → start.ledger.state.current y = k.ledger.state.current y) ∧
    (∀ y, start.ledger.state.transient y 0 = 0) ∧
    (∀ slot, slot ≠ tag → start.ledger.state.current addr slot = k.ledger.state.current addr slot) ∧
    start.ledger.state.current addr tag = if o.exit.success then 1 else k.ledger.state.current addr tag

theorem boundaryAt {k : State} {addr sender : Address} {op : Opening} {gas : Nat}
    {charge : Nat} {need : State → Frame → Nat}
    (ran : let i := change addr sender op gas
      World.Execution.run (i.credit k) i.frame =
        some (adminReceipt cfg (i.credit k) {i.frame with gas := i.frame.gas - charge}))
    (access : let i := change addr sender op gas
      (adminReceipt cfg (i.credit k) {i.frame with gas := i.frame.gas - charge}).exit.success = true ↔
        MayUpgrade cfg i.frame ∧ need (i.credit k) i.frame ≤ i.frame.gas) :
    BoundaryAt charge need cfg addr k (change addr sender op gas) := by
  let i := change addr sender op gas
  change World.Execution.run (i.credit k) i.frame =
    some (adminReceipt cfg (i.credit k) {i.frame with gas := i.frame.gas - charge}) at ran
  have paid := ServiceReplay.Request.free.payable (i := i) ⟨rfl,rfl⟩ k
  unfold BoundaryAt
  refine ⟨?_,?_,access,Request.installed ran,?_,?_,?_,?_⟩
  · change driveJournal k [i] = _
    simp [driveJournal,paid,ran]
    exact ⟨rfl,rfl⟩
  all_goals
    simp only [adminReceipt]
    split <;> split <;> first
      | rfl
      | (intro y; rfl)
      | (intro y ne; simp [change,Request.settle,Attempt.finish,Exit.success,
          Request.credit,Calls.Ledger.transfer,Request.before,Invocation.enter,
          Opening.enter,upgraded,patch,project,EVM.Storage.State.store,ne])
      | simp [change,Request.settle,Attempt.finish,Exit.success,upgraded,patch,EVM.Storage.State.store]

abbrev Boundary := BoundaryAt 0 adminNeed

theorem boundary {k : State} {addr : Address}
    (proxy : k.ledger.code addr = cfg.runtime) (native : Calls.precompile addr = false)
    (sender : Address) (op : Opening) (gas : Nat) : Boundary cfg addr k (change addr sender op gas) := by
  let i := change addr sender op gas
  have hit : EVM.read 4 i.frame.data = selector :=
    show EVM.read 4 [0xd5,0x5e,0xc6,0x97] = selector by decide +kernel
  have ran := adminRun (d := cfg) (j := i.credit k) (f := i.frame) native
    (by rw [i.images]; exact proxy) hit
  exact boundaryAt ran (activate_iff cfg _ _ hit)

/-- The boundary call has its own transaction opening. Its actual post-state,
    including on failure, is the entry for the entire second journal. -/
def viaAt (charge : Nat) (need : State → Frame → Nat) (d : Config)
    (txs : List Transaction) (x : Address) (boot code : Bytes)
    (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool := true) : Audit :=
  fun j item net _ qs k =>
    x ≠ item.target ∧ j.ledger.code x = code ∧ k.ledger.code x = code ∧
    ∀ sender op gas,
      let i := change item.target sender op gas
      let start := i.settle k (adminReceipt d (i.credit k) {i.frame with gas := i.frame.gas - charge})
      BoundaryAt charge need d item.target k i ∧
      ∀ ys, ServiceRoots.admission (net.map (snapshot start)) start ys = true →
        ∃ rs final, driveJournal start ys = some (rs,final) ∧ final.ledger.code x = code ∧
          (PairScope.check (fun key => LP.limit key.1 key.2) (Provider.keys txs x ds r w qs rs) = true →
            Provider.Chain txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded
              qs rs j k start final)

def via (d : Config) (txs : List Transaction) (x : Address) (boot code : Bytes)
    (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool := true) : Audit :=
  viaAt 0 adminNeed d txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded

theorem viaRuleAt {charge : Nat} {need : State → Frame → Nat} {host : Bytes}
    (establish : ∀ {k : State} {addr : Address}, k.ledger.code addr = host →
      Calls.precompile addr = false → ∀ sender op gas,
        BoundaryAt charge need cfg addr k (change addr sender op gas))
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (localProof : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (safeImage : guarded = false → Unlocked.image code = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (hit : ((init,host)::peers)[i]? = some (boot,code)) (mem : (i,x) ∈ roles)
    (active : Bootstrap.starts i x txs = true) :
    Applies init host peers roles txs
      (viaAt charge need cfg txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded) := by
  intro d s fee found made j item net ready origin xs qs k fit ran
  obtain ⟨away,image,kept,images,resume⟩ := acrossRule cert localProof safeImage quiet hit mem active
    found made ready origin fit ran
  refine ⟨away,image,kept,?_⟩
  intro sender op gas req start
  have installed : k.ledger.code item.target = host := by
    rw [images]; exact ready.installed item (.head _)
  have crossed := establish installed (ready.linked item (.head _)).native sender op gas
  refine ⟨crossed,?_⟩
  obtain ⟨_,_,_,stable,same,clean,_⟩ := crossed
  have accepted : ∀ a, Coverage.accepts (start.ledger.code a) = true := by
    change start.ledger.code = k.ledger.code at stable
    rw [stable,images]
    exact ready.covered
  obtain ⟨installed,linked⟩ := relink (net := net) (fun v m => (ready.linked v m).native) accepted
  intro ys admit
  obtain ⟨rs,final,played,_⟩ := ServiceRoots.certify installed linked (fun _ m => m) _ ys
    ((ServiceRoots.decideAdmission installed linked ys).mp admit)
  exact ⟨rs,final,played,(resume start (same x away) ((congrFun stable x).trans kept)
      (clean x) accepted).2 ys admit rs final played⟩

theorem viaRule
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (localProof : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (safeImage : guarded = false → Unlocked.image code = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (hit : ((init,cfg.runtime)::peers)[i]? = some (boot,code)) (mem : (i,x) ∈ roles)
    (active : Bootstrap.starts i x txs = true) :
    Applies init cfg.runtime peers roles txs
      (via cfg txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded) := by
  exact viaRuleAt (cfg := cfg) (charge := 0) (need := adminNeed) boundary
    cert localProof safeImage quiet hit mem active

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork.Proxy
