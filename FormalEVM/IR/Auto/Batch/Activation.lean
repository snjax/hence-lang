import FormalEVM.IR.Auto.Batch.ProjectReplay
import FormalEVM.IR.Auto.Batch.RoleHistory

/-! Obtain the initial ledger of a linked Fixed deployment by executing a
    concrete prefix. From the first client CREATE, an arbitrary series of
    direct invocations has both a source history and the peer accounting
    certified for these images, on the same receipts and final ledger. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open EVM World.Execution DSL.Fixed Coverage FrameProof Timed

structure Start where
  peers : World.Calls.Ledger Accounts
  tx : Transaction

def Start.request (d : Start) : Creation.Request :=
  ⟨d.tx.now,d.tx.sender,d.tx.target,0,d.tx.limit,[]⟩

/-- Replay through and including the client deployment. In particular this
    checks freshness, runtime, gas and logs, and preserves the preceding ledger. -/
def locate (images : Images) (txs : List Transaction) : Option Start := do
  let mut j : State := {ledger := {state := {}}}
  for t in txs do
    let .ok next := checkTx images j t | none
    if t.deploy == some 0 then return ⟨j.ledger,t⟩
    j := next
  none

variable {σ : Type}

def readyAt (init rt : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (d : Start) :=
  !World.Calls.precompile d.request.addr &&
  (Creation.run (init ++ d.tx.input) d.request matches .created ..) &&
  match invoke ctor d.request (decode plan.types.length d.tx.input) with
  | .done a =>
    Remote.pins (fun b => if b = d.request.addr then rt else d.peers.code b) (targets a) codes
  | _ => false

def activation (init rt : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (peers : Images) (txs : List Transaction) :=
  (locate ((init,rt) :: peers) txs).any (readyAt init rt plan ctor targets codes)

abbrev Accounting := World.Address → World.Calls.Ledger Accounts → State → List Invocation →
  List Outcome → State → Prop

/-- No assumption about successful creation, the selected role addresses or the
    code map remains. Any extra premises inside the accounting law still apply.
    Subsequent actions by other contracts outside these calls are not included. -/
def FromActivation (init rt : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop)
    (targets : σ → List Nat) (codes : List Bytes) (accounted : Accounting)
    (peers : Images) (txs : List Transaction) : Prop :=
  ∃ d s fee a, locate ((init,rt) :: peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    invoke ctor d.request (decode plan.types.length d.tx.input) = .done a ∧
    Exact (encode a) s ∧ inv a ∧
    ∀ (op : Opening) (calls : List Invocation),
      (∀ i ∈ calls, Direct d.request.addr i.frame) →
      let entry := Creation.activate d.request.addr rt s d.peers op
      ∃ receipts final b,
        series calls entry = some (receipts,final) ∧
        Remote.pins final.ledger.code (targets a) codes = true ∧
        Explains (Online d.request.addr rt (fun z t => ready z t ∧ targets z = targets a))
          (StrictStep router ds groups encode) calls entry a receipts final b ∧
        Online d.request.addr rt ready final b ∧ targets b = targets a ∧ DSL.Fixed.History ds a b ∧
        Exact (encode b) (project final d.request.addr) ∧ final.ledger.state.transient d.request.addr 0 = 0 ∧
        accounted d.request.addr d.peers entry calls receipts final

theorem fromActivation {init rt : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {ready : σ → Storage.State → Prop} {codes : List Bytes}
    {accounted : Accounting} {peers : Images} {txs : List Transaction}
    (total : TotalWithChecks (fun images ns => Remote.pins images ns codes = true)
      init rt plan ctor encode inv router ds groups ready targets)
    (peer : PeerHistory init rt plan ctor targets codes accounted)
    (checked : activation init rt plan ctor targets codes peers txs = true) :
    FromActivation init rt plan ctor encode inv router ds groups ready targets codes accounted peers txs := by
  unfold activation at checked
  cases atStart : locate ((init,rt) :: peers) txs with
  | none => rw [atStart] at checked; contradiction
  | some d =>
    rw [atStart] at checked
    simp only [Option.any,readyAt,Bool.and_eq_true,Bool.not_eq_true'] at checked
    obtain ⟨⟨ordinary,created⟩,images⟩ := checked
    split at created <;> try contradiction
    rename_i code s fee deployed
    split at images <;> try contradiction
    rename_i a source
    have pin : ∀ z, invoke ctor d.request (decode plan.types.length d.tx.input) = .done z →
        Remote.pins (fun b => if b = d.request.addr then rt else d.peers.code b) (targets z) codes = true := by
      intro z hz
      rw [source] at hz
      cases hz
      exact images
    obtain ⟨_,_,_,_,_,_,rfl,x,_,initial,exactSlots,safe,_⟩ :=
      total d.peers {} [] deployed ordinary (by simp) pin
    rw [source] at initial
    cases initial
    refine ⟨d,s,fee,a,atStart,deployed,source,exactSlots,safe,?_⟩
    intro op calls direct
    obtain ⟨rs,j,run,same,_,_,_,x,b,start,_,_,steps,online,fixed,hist,slots,free⟩ :=
      total d.peers op calls deployed ordinary direct pin
    obtain ⟨_,_,other,both⟩ := peer d.peers op calls deployed ordinary direct pin
    rw [source] at start
    cases start
    rw [run] at other
    cases other
    exact ⟨rs,j,b,run,same.symm ▸ images,steps,online,fixed,hist,slots,free,both⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay
