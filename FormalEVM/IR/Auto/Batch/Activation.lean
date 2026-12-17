import FormalEVM.World.CodeObservations
import FormalEVM.IR.Auto.Batch.ProjectReplay
import FormalEVM.IR.Auto.Batch.RoleHistory

/-! Obtain the initial ledger of a linked Fixed deployment by executing a
    concrete prefix. From the first client CREATE, an arbitrary series of
    direct invocations has both a source history and the peer accounting
    certified for these images, on the same receipts and final ledger.
    Additionally, arbitrary interleavings with verified local peers preserve
    the client history and storage, without presupposing peer accounting. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open EVM World.Execution DSL.Fixed Coverage FrameProof Timed

structure Start where
  peers : World.Calls.Ledger Accounts
  tx : Transaction

def Start.request (d : Start) : Creation.Request :=
  ⟨d.tx.now,d.tx.sender,d.tx.target,0,d.tx.limit,d.tx.access⟩

def locateFrom (images : Images) : State → List Transaction → Option Start
  | _, [] => none
  | j, t :: ts =>
    match checkTx images j t with
    | .error _ => none
    | .ok next => if t.deploy == some 0 then some ⟨j.ledger,t⟩ else locateFrom images next ts

/-- Replay through and including the client deployment. In particular this
    checks freshness, runtime, gas and logs, and preserves the preceding ledger. -/
def locate (images : Images) (txs : List Transaction) : Option Start :=
  locateFrom images {ledger := {state := {}}} txs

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
    World.Calls.precompile d.request.addr = false ∧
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
    refine ⟨d,s,fee,a,atStart,ordinary,deployed,source,exactSlots,safe,?_⟩
    intro op calls direct
    obtain ⟨rs,j,run,same,_,_,_,x,b,start,_,_,steps,online,fixed,hist,slots,free⟩ :=
      total d.peers op calls deployed ordinary direct pin
    obtain ⟨_,_,other,both⟩ := peer d.peers op calls deployed ordinary direct pin
    rw [source] at start
    cases start
    rw [run] at other
    cases other
    exact ⟨rs,j,b,run,same.symm ▸ images,steps,online,fixed,hist,slots,free,both⟩

/-- A public root can expose its entire bytecode or a subset of selectors.
    In either case the image must be exactly the one installed at activation. -/
structure Root where
  addr : World.Address
  code : Bytes
  tags : Option (List Nat)

def publicRoles (roots : List Root) (images : Remote.Images) :=
  roots.all fun r => !World.Calls.precompile r.addr && (images r.addr == r.code) &&
    match r.tags with
    | none => World.Execution.Coverage.localOnly r.code
    | some tags => Remote.Local.checkTags tags r.code

def access (init rt : Bytes) (peers : Images) (txs : List Transaction) (roots : List Root) :=
  (locate ((init,rt) :: peers) txs).any fun d =>
    publicRoles roots (fun b => if b = d.request.addr then rt else d.peers.code b)

def Root.admits (r : Root) (f : World.Frame) : Prop :=
  f.codeAt = r.addr ∧ match r.tags with
    | none => True
    | some tags => Region.sig (World.Pure.input f) ∈ tags

/-- Widening the tag set is safe only when bytecode execution itself is
    certified local. In particular this covers dispatch failures. -/
def Root.localAt (r : Root) (f : World.Frame) :=
  ∀ e gas s, (Storage.run r.code (World.Pure.input f) e gas s).1 ≠ .unsupported

def Root.permits (r : Root) (f : World.Frame) :=
  f.codeAt = r.addr ∧ (r.admits f ∨ r.localAt f)

def Allowed (roots : List Root) (client : World.Address) (f : World.Frame) :=
  f.codeAt = f.owner ∧ (f.owner = client ∨ ∃ r ∈ roots, r.permits f)

theorem receiptOfPermitted {roots : List Root} {j : State} {f : World.Frame}
    (checked : publicRoles roots j.ledger.code = true)
    (selected : ∃ r ∈ roots, r.permits f) :
    ∃ o, World.Execution.run j f = some o ∧ o.observed = [] := by
  obtain ⟨⟨addr,c,tags⟩,mem,same,hit⟩ := selected
  have passed := List.all_eq_true.mp checked _ mem
  change f.codeAt = addr at same
  subst addr
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at passed
  obtain ⟨⟨native,loaded⟩,scanned⟩ := passed
  cases tags with
  | none =>
    obtain ⟨o,ran⟩ := World.Execution.Coverage.local_total scanned loaded native
    exact ⟨o,ran,World.Execution.Coverage.local_quiet scanned loaded ran⟩
  | some tags =>
    have good : (localRun j f).1 ≠ .unsupported := by
      unfold localRun
      rw [loaded]
      rcases hit with tagged | proved
      · exact Remote.Local.tagged scanned tagged.2
      · exact proved _ _ _
    rw [run_storage native good, observe]
    cases h : (localRun j f).1
    · exact ⟨_,rfl,rfl⟩
    · exact ⟨_,rfl,rfl⟩
    · exact False.elim (good h)

/-- Peer transactions can change the peer's own state, but cannot observe
    the client through a nested call or write the client's storage. -/
def MixedStep (client : World.Address) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (encode : σ → List Nat) (P : Remote.EffectLaw)
    (j : State) (a : σ) (f : World.Frame) (o : Outcome) (b : σ) :=
  if f.owner = client then StrictStep router ds groups encode j a f o b ∧
    Remote.Delivered P j.ledger.code f.owner [] o.observed
  else b = a ∧ o.observed = [] ∧ Remote.Between f.owner j o.pending

def Across (client : World.Address) (rt : Bytes) (ready : σ → Storage.State → Prop)
    (images : Remote.Images) (ds : List (Endpoint σ)) (encode : σ → List Nat)
    (a : σ) (k : State) (z : σ) :=
  Online client rt ready k z ∧ k.ledger.code = images ∧
  Exact (encode z) (project k client) ∧ k.ledger.state.transient client 0 = 0 ∧
  DSL.Fixed.History ds a z

def MixedFromActivation (init rt : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop)
    (targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw)
    (peers : Images) (txs : List Transaction) (roots : List Root) : Prop :=
  ∃ d s fee a, locate ((init,rt) :: peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    invoke ctor d.request (decode plan.types.length d.tx.input) = .done a ∧ inv a ∧
    ∀ (op : Opening) (calls : List Invocation),
      (∀ i ∈ calls, Allowed roots d.request.addr i.frame) →
      let entry := Creation.activate d.request.addr rt s d.peers op
      ∃ receipts final b,
        series calls entry = some (receipts,final) ∧
        Explains (Across d.request.addr rt ready entry.ledger.code ds encode a)
          (MixedStep d.request.addr router ds groups encode P) calls entry a receipts final b ∧
        Across d.request.addr rt ready entry.ledger.code ds encode a final b ∧
        Remote.pins final.ledger.code (targets b) codes = true

set_option maxHeartbeats 1200000 in
theorem mixedFromActivation {init rt : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {ready : σ → Storage.State → Prop} {codes : List Bytes}
    {events : List Event} {roles : List (List Header)} {P : Remote.EffectLaw}
    {accounted : Accounting} {peers : Images} {txs : List Transaction} {roots : List Root}
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (supplied : Remote.Supplies roles codes) (bound : BoundRoles router ds groups encode targets codes P)
    (base : FromActivation init rt plan ctor encode inv router ds groups ready targets codes accounted peers txs)
    (checked : access init rt peers txs roots = true) :
    MixedFromActivation init rt plan ctor encode inv router ds groups ready targets codes P peers txs roots := by
  obtain ⟨d,s,fee,a,found,native,deployed,source,_,safe,direct⟩ := base
  rw [access,found] at checked
  refine ⟨d,s,fee,a,found,deployed,source,safe,?_⟩
  intro op calls admissible
  let entry := Creation.activate d.request.addr rt s d.peers op
  have selected : publicRoles roots entry.ledger.code = true := checked
  obtain ⟨rs,j,b,ran,pins,path,_,_,_,initial,unlocked,_⟩ := direct op [] (by simp)
  have start : Online d.request.addr rt ready entry a ∧
      Exact (encode a) (project entry d.request.addr) ∧ entry.ledger.state.transient d.request.addr 0 = 0 := by
    cases path with | nil h => exact ⟨⟨h.1,h.2.1⟩,initial,unlocked⟩
  have pins : Remote.pins entry.ledger.code (targets a) codes = true := by
    cases Option.some.inj ran
    exact pins
  let link := Across d.request.addr rt ready entry.ledger.code ds encode a
  let next := MixedStep d.request.addr router ds groups encode P
  have pinned : ∀ {j z}, link j z → Remote.pins j.ledger.code (targets z) codes = true := by
    intro k z h
    rw [h.2.1,(fixed.stable a).history rfl h.2.2.2.2]
    exact pins
  suffices ∃ rs k z, series calls entry = some (rs,k) ∧
      Explains link next calls entry a rs k z ∧ link k z by
    obtain ⟨rs,k,z,exec,steps,last⟩ := this
    exact ⟨rs,k,z,exec,steps,last,pinned last⟩
  apply explainSeries (allowed := Allowed roots d.request.addr) _ _
    ⟨start.1,rfl,start.2.1,start.2.2,.nil⟩ admissible
  · exact fun ⟨h,code,full,_,past⟩ _ => ⟨⟨h.1,cert.closed.openTxn h.2 rfl⟩,code,full,rfl,past⟩
  intro k z f live offered
  have loaded := pinned live
  obtain ⟨online,same,full,free,past⟩ := live
  obtain ⟨self,choices⟩ := offered
  by_cases owner : f.owner = d.request.addr
  · have supported : SupportedAt ds groups k z f := by
      intro _ _ method mem _ _ _ _ _ _ _
      have used : (Remote.program method z k f).Requests (Routed roles (targets z)) := routes method mem z _ _
      exact used.weaken (fun _ h => Remote.servesRouted supplied loaded h)
    have own : Direct d.request.addr f := ⟨self.trans owner,owner⟩
    have image : k.ledger.code f.codeAt = rt := own.1.symm ▸ online.1
    obtain ⟨o,actual⟩ := (cert.runtime.classify cert.supplied image (by rw [own.1,native])
      self (a := z) (by rw [owner];exact online.2)).existsReceipt supported
    obtain ⟨b,step,post⟩ := cert.runtime.strictNext cert.supplied cert.closed online own actual
    refine ⟨o,b,actual,?_,post,Remote.keepImages same actual,?_,?_,step.step.advance past⟩
    · unfold next
      rw [MixedStep,ite_eq_left owner]
      exact ⟨step,bound step loaded⟩
    · cases step.step with
      | abort _ back => exact back.symm ▸ full
      | commit _ _ _ _ _ _ _ _ change _ =>
        rw [owner] at change
        exact full.after cert.width change
    · cases step.step with
      | abort _ back => rw [back]; exact free
      | commit _ _ _ _ _ _ _ _ _ release => rwa [owner] at release
  obtain ⟨o,actual,quiet⟩ := receiptOfPermitted (j:=k) (roots:=roots) (by rw [same];exact selected)
    (choices.resolve_left owner)
  have diff := Remote.Between.unobserved actual quiet
  have image := Remote.keepImages same actual
  have keep := diff.storage _ (Ne.symm owner)
  refine ⟨o,z,actual,?_,⟨?_,cert.closed.openTxn online.2 keep⟩,image,keep.trans full,
    diff.free _ (Ne.symm owner) free,past⟩
  · unfold next
    rw [MixedStep,ite_eq_right owner]
    exact ⟨rfl,quiet,diff⟩
  rw [image,←same]
  exact online.1

end FormalEVM.IR.Auto.Batch.ProjectReplay
