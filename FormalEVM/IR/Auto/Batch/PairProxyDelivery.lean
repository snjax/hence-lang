import FormalEVM.IR.Auto.Batch.PairProxyTotal

/-! Concrete requests for a proxy with two local Fixed implementations.
    A fresh deployment installs the proxy with exactly the first DSL's
    constructor and layout. Peer code can be attached by a separate deployment certificate. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution DSL.Fixed FrameProof Coverage PairHistory
open Proof.Account.Proxy ServiceReplay ProxyJournal

attribute [local irreducible] World.Execution.run eval World.Execution.drive
set_option maxHeartbeats 600000
variable {α β : Type}

structure Scenario where
  config : Config
  proxy : Bytes
  first : Bytes
  second : Bytes
  request : Creation.Request
  data : Bytes
  calls : List ServiceReplay.Request
  expected : List World.Exit

def Scenario.images (sc : Scenario) : World.Calls.Ledger Accounts :=
  {state := {}, code := fun x =>
    if x = sc.config.first then sc.first else if x = sc.config.second then sc.second else []}

def Scenario.installed (sc : Scenario) (s : Storage.State)
    (peers : World.Calls.Ledger Accounts := sc.images) : State :=
  Creation.activate sc.request.addr sc.proxy s peers {}

private def visit (sc : Scenario) (q : RecordedCall) (target : World.Address) : Bool :=
  q.keep && q.receipt.exit.success && q.receipt.observed.any (fun e =>
    e.kind == .delegateCall && e.frame.codeAt == target && e.frame.owner == sc.request.addr &&
    e.frame.sender == q.frame.sender && e.frame.data == q.frame.data)

/-- Reject a vacuous upgrade, a discarded admin write, or a history in
    which only one implementation successfully handled a request. -/
def Scenario.matches (sc : Scenario) (qs : List RecordedCall) : Bool :=
  qs.map (fun q => q.receipt.exit) == sc.expected &&
  qs.any (fun q => visit sc q sc.config.first) &&
  qs.any (fun q => q.keep && q.receipt.exit.success && q.frame.sender == sc.config.admin &&
    EVM.read 4 q.frame.data == Proof.Account.Proxy.selector &&
    q.before.current tag == 0 && q.after.current tag == 1) &&
  qs.any (fun q => visit sc q sc.config.second)

/-- The executable projection omits noncomputable storage functions.
    Group locality is discharged separately on the certified groups. -/
def test (sc : Scenario) (wrapper first second : Bytes) (plan : Timed.Plan)
    (ds : List (Endpoint α)) (ds' : List (Endpoint β)) (r w r' w' : List Nat)
    (peers : World.Calls.Ledger Accounts := sc.images) : Bool :=
  Timed.checked wrapper sc.proxy plan && decide (wrapper.length + 32*plan.types.length ≤ 49152) &&
  match Creation.run (wrapper ++ sc.data) sc.request with
  | .created _ s _ =>
    match ProxyJournal.replay sc.config sc.request.addr first second (sc.installed s peers) sc.calls with
    | some (qs,_) =>
      let entries := (qs.flatMap fun q => PairScope.keys ds r w (child sc.config q.entry q.frame)) ++
        (qs.flatMap fun q => PairScope.keys ds' r' w' (child sc.config q.entry q.frame))
      sc.proxy == sc.config.runtime && sc.first == first && sc.second == second &&
        sc.matches qs && clearABI ds && clearABI ds' && protects entries tag &&
        PairScope.check (fun k => LP.limit k.1 k.2) entries
    | none => false
  | _ => false

def Delivered (sc : Scenario) (wrapper : Bytes) (plan : Timed.Plan) (ctor : Constructor α)
    (left : Model α) (right : Model β) (extend : α → β)
    (peers : World.Calls.Ledger Accounts := sc.images) : Prop :=
  sc.proxy = sc.config.runtime ∧ sc.first = left.code ∧ sc.second = right.code ∧
  Timed.Verified wrapper sc.proxy plan ctor left.slots
    (fun a => left.safe a ∧ left.pairs a = fun _ _ => 0) ∧
  ∃ s fee a qs k last,
    let j := sc.installed s peers
    let keys := joint sc.config left right qs
    let live := PairScope.scope keys
    Creation.run (wrapper ++ sc.data) sc.request = .created sc.proxy s fee ∧
    Timed.invoke ctor sc.request (decode plan.types.length sc.data) = .done a ∧
    Timed.Exact (left.slots a) s ∧
    driveJournal j sc.calls = some (qs,k) ∧ sc.matches qs = true ∧
    Checked left right extend keys ∧
    (∃ t, Recorded sc.config.runtime sc.request.addr
      (Admitted sc.config left.code right.code) (project j sc.request.addr) qs t ∧
      k.ledger.state.current sc.request.addr = t.current) ∧
    Audit left right extend sc.config live (.inl a) qs last ∧
    Tracks left right live last (project k sc.request.addr)

/-- The wrapper has different CODECOPY/MLOAD offsets and returns a different
    runtime. Checking these bytes against the same constructor plan reuses
    all source-level obligations, including the initial credit. -/
theorem deliver {sc : Scenario} {wrapper boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor α}
    {slots : α → List Nat} {pairs : α → Nat → Nat → Nat} {safe : α → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint α)}
    {gs : List (Group α)} {r w : List Nat} {guarded : Bool}
    {previous current : List String} {extend : α → β} {right : Model β}
    {peers : World.Calls.Ledger Accounts}
    (earlier : PairCertificate boot code plan ctor slots pairs safe router events ds gs r w guarded)
    (later : right.Verified)
    (migration : Migration previous current slots right.slots pairs right.pairs safe right.safe extend)
    (localE : localRows gs = true) (localL : localRows right.gs = true)
    (ok : test sc wrapper code right.code plan ds right.ds r w right.r right.w peers = true) :
    Delivered sc wrapper plan ctor (Model.ofCertificate earlier) right extend peers := by
  unfold test at ok
  obtain ⟨checkedInit,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨checkedBytes,size⟩ := Bool.and_eq_true_iff.mp checkedInit
  have installed : Timed.Verified wrapper sc.proxy plan ctor slots
      (fun a => safe a ∧ pairs a = fun _ _ => 0) :=
    ⟨checkedBytes,of_decide_eq_true size,earlier.installed.abi,earlier.installed.link⟩
  cases created : Creation.run (wrapper ++ sc.data) sc.request <;> rw [created] at ok <;>
    try contradiction
  rename_i rt s fee
  dsimp only at ok
  cases executed : ProxyJournal.replay sc.config sc.request.addr code right.code (sc.installed s peers) sc.calls with
  | none => rw [executed] at ok; contradiction
  | some pair =>
    rcases pair with ⟨qs,k⟩
    rw [executed] at ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨proxy,first⟩,second⟩,outputs⟩,clear⟩,clear'⟩,protectedKeys⟩,separated⟩ := ok
    let left := Model.ofCertificate earlier
    have checked : accepts sc.config left right qs = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨localE,clear⟩,Bool.and_eq_true_iff.mpr ⟨localL,clear'⟩⟩,
        protectedKeys⟩,separated⟩
    have played : simulate left right sc.config sc.request.addr (sc.installed s peers) sc.calls =
        some (qs,k) := by
      unfold simulate
      change ProxyJournal.replay sc.config sc.request.addr left.code right.code (sc.installed s peers) sc.calls =
        some (qs,k) at executed
      rw [executed]
      simp only [Option.bind,bind,checked,ite_true]
      rfl
    obtain ⟨_,_,img,a,source,exactSlots,valid,good,zero⟩ := installed.deployed created
    subst rt
    have start : Ready (PairScope.scope (joint sc.config left right qs)) slots pairs safe a s :=
      ⟨PairState.Represents.initial exactSlots zero (earlier.disjoint a),valid,good,
        by rw [zero]; exact fun _ _ => (by decide : 0 < modulus)⟩
    have ready : left.tracks (PairScope.scope (joint sc.config left right qs)) a
        (project (sc.installed s peers) sc.request.addr) :=
      start.same (by unfold Scenario.installed; exact Creation.activated.2)
    obtain ⟨ran,agreement,record,z,path,post⟩ := certify (Model.verified earlier) later
      migration played ready
    exact ⟨proxy,first,second,installed,s,fee,a,qs,k,z,created,source,exactSlots,ran,outputs,
      agreement,record,path,post⟩

/-- A concrete delivery fixes code and constructor certificates. Reuse only
    those static facts, never its receipts or its allowance footprint, when
    proving the quantified guarantee. -/
theorem Delivered.generalize {sc : Scenario} {wrapper : Bytes} {plan : Timed.Plan}
    {ctor : Constructor α} {left : Model α} {right : Model β} {extend : α → β}
    {peers : World.Calls.Ledger Accounts}
    (delivered : Delivered sc wrapper plan ctor left right extend peers)
    (earlier : Replies left.ds) (later : Replies right.ds) :
    Universal sc.config wrapper plan ctor left right extend ∧
    Delivered sc wrapper plan ctor left right extend peers := by
  refine ⟨?_,delivered⟩
  obtain ⟨proxy,_,_,installed,_,_,_,_,_,_,_,_,_,_,_,checked,_⟩ := delivered
  rw [proxy] at installed
  exact checked.universal installed ⟨earlier,later⟩

end FormalEVM.IR.Auto.Batch.PairProxy
