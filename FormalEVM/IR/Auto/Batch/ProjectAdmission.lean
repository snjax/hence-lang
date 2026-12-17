import FormalEVM.IR.Auto.Batch.ProjectTemplate
import FormalEVM.IR.Auto.Batch.PairMixedTotal

/-! An ABI-only sufficient condition for admitting arbitrary future calls to
a project with fixed routes and local providers. No receipt, gas estimate,
execution prefix or source state enters the input check. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
open World World.Execution Proof ServiceReplay DSL.Fixed FrameProof ProjectNetwork
attribute [local irreducible] World.Execution.run World.Execution.step Creation.run series

variable {σ : Type} {ds : List (Endpoint σ)} {r w : List Nat}
    {declared : List (Nat × Address)} {images : Images} {j : State} {item : Bundle.Item}

def invocations (xs : List ServiceReplay.Request) := xs.map Request.toInvocation

/-- This subset of the general journal commits the actual EVM result of
every request, including reverts. Gas is arbitrary. ETH transfers and fee
settlement remain on the general journal path. -/
def directCalls (owner : Address)
    (declared : List (Nat × Address)) (xs : List ServiceReplay.Request) : Bool :=
  xs.all (fun i => i.frame.value == 0 && i.fee.isNone && i.keep &&
    i.frame.codeAt == i.frame.owner && (owner :: declared.map Prod.snd).contains i.frame.owner)

def rootKeys (ds : List (Endpoint σ)) (r w : List Nat) (owner : Address)
    (xs : List ServiceReplay.Request) :=
  PairScope.collect ds r w ((invocations xs).filter (fun i => i.frame.owner == owner))

def eligible (ds : List (Endpoint σ)) (r w : List Nat) (owner : Address)
    (declared : List (Nat × Address)) (xs : List ServiceReplay.Request) : Bool :=
  directCalls owner declared xs &&
  PairScope.check (fun k => LP.limit k.1 k.2) (rootKeys ds r w owner xs)

private theorem ofSeries {net : List Bundle.Item} {xs : List ServiceReplay.Request}
    {receipts : List Outcome} {last : State}
    (inputs : ∀ i ∈ xs, i.free ∧ i.keep = true ∧ i.frame.codeAt = i.frame.owner ∧
      i.frame.owner ∈ Bundle.sites net)
    (ran : series (invocations xs) j = some (receipts,last)) :
    ServiceRoots.Admits net (fun _ _ => True) Coverage.Ordinary j xs := by
  induction xs generalizing j receipts with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨free,keep,direct,site⟩ := inputs i (.head _)
    rw [invocations,List.map_cons,series] at ran
    obtain ⟨o,exec,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨rs,k⟩,next,endEq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj endEq
    have entry : i.before j = i.enter j := by simp [Request.before,free.2]
    have credit : i.credit j = i.enter j := by simp [Request.credit,entry,Calls.Ledger.transfer,free.1]
    refine ⟨free.payable _,site,direct,trivial,ServiceRoots.ordinaryOfRun (credit.symm ▸ exec),?_⟩
    intro v actual
    rw [credit] at actual
    cases Option.some.inj (exec.symm.trans actual)
    have settled : i.settle j o = o.pending := by
      cases good : o.exit.success
      · simpa [Request.settle,keep,entry,free.2,Attempt.finish,good] using (Rollback.ofRun exec good).pending.symm
      · simp [Request.settle,keep,free.2,Attempt.finish,good]
    rw [settled]
    exact ih (fun _ mem => inputs _ (.tail _ mem)) next

def providerCodes (images : Images) (declared : List (Nat × Address)) :=
  declared.map fun role => (images[role.1]?.getD ([],[])).2

theorem pinnedRoles {all : List (Nat × Address)} (ready : Ready images all j item)
    (subset : declared ⊆ all) :
    Remote.pins j.ledger.code (declared.map (fun role => role.2.val)) (providerCodes images declared) = true ∧
    ∀ x ∈ declared.map Prod.snd, Calls.precompile x = false ∧ j.ledger.code x ∈ providerCodes images declared := by
  have each (role : Nat × Address) (mem : role ∈ declared) :
      Calls.precompile role.2 = false ∧ j.ledger.code role.2 = (images[role.1]?.getD ([],[])).2 :=
    ⟨(ready.linked _ (role_mem (subset mem))).native,ready.installed _ (role_mem (subset mem))⟩
  clear ready subset
  constructor
  · induction declared with
    | nil => rfl
    | cons d ds ih =>
      obtain ⟨native,loaded⟩ := each d (.head _)
      have tail := ih (fun _ mem => each _ (.tail _ mem))
      simp [providerCodes] at tail
      simp [providerCodes,Remote.pins,Remote.registered,d.2.isLt,native,loaded,tail]
  · intro x mem
    obtain ⟨role,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨native,loaded⟩ := each role m
    exact ⟨native,List.mem_map.mpr ⟨role,m,loaded.symm⟩⟩

variable {boot rt : Bytes} {others : Images} {ps : List Deploy} {c : Deploy}
    {ctor : Constructor σ} {targets : σ → List Nat}
    {p : Timed.Plan} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
    {safe : σ → Prop} {router : Bucket.Plan} {events : List Event}
    {gs : List (IR.Auto.Coverage.Group σ)} {interfaces : List (List DSL.Fixed.Header)} {codes : List Bytes}

/-- The same setup as Family, with a sufficient input predicate depending
only on addresses and ABI data. The original audit still sees every child
and must check each provider's allowance keys independently. -/
def StaticAdmission (boot rt : Bytes) (others : Images) (ctor : Constructor σ)
    (targets : σ → List Nat) (ps : List Deploy) (c : Deploy) (declared : List (Nat × Address))
    (ds : List (Endpoint σ)) (r w : List Nat) : Prop :=
  let images := (boot,rt)::others
  Valid images ps c → roles ps = declared → Selects ctor targets ps c →
  ∃ d s fee, locate images (history images ps c) = some d ∧
    Creation.run (boot ++ d.tx.input) d.request = .created rt s fee ∧
    let start := Creation.activate d.request.addr rt s d.peers {}
    let root := client d boot rt s fee
    Ready images declared start root ∧ ∀ xs, eligible ds r w c.addr declared xs = true →
      ServiceRoots.admission (plan images declared start root) start xs = true

theorem activated {d : Start} {s : EVM.Storage.State} {fee : Nat}
    (cert : PairCertificate boot rt p ctor slots pairs safe router events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes interfaces targets ds)
    (providers : Remote.Supplies interfaces codes)
    (leaves : codes.all World.Execution.Coverage.localOnly = true)
    (matching : providerCodes ((boot,rt)::others) declared = codes)
    (created : Creation.run (boot ++ d.tx.input) d.request = .created rt s fee)
    (ready : Ready ((boot,rt)::others) declared (Creation.activate d.request.addr rt s d.peers {})
      (client d boot rt s fee))
    (selected : ∀ z, ctor.init ⟨d.tx.sender.val,d.tx.target.val,d.tx.now.val⟩
      (decode (ctor.inputs.flatMap Field.layout).length d.tx.input) = .done z →
      targets z = declared.map (fun role => role.2.val)) :
    let start := Creation.activate d.request.addr rt s d.peers {}
    let root := client d boot rt s fee
    ∀ xs, eligible ds r w d.request.addr declared xs = true →
      ServiceRoots.admission (plan ((boot,rt)::others) declared start root) start xs = true := by
  let images := (boot,rt)::others
  obtain ⟨_,_,_,z,initial,exactSlots,valid,good,zero⟩ := cert.installed.deployed created
  have width := congrArg List.length cert.installed.abi
  simp only [List.length_map] at width
  unfold Timed.invoke Start.request at initial
  rw [width] at initial
  have picked := selected z initial
  obtain ⟨pins,localCodes⟩ := pinnedRoles ready (List.Subset.refl _)
  rw [matching,← picked] at pins
  let start := Creation.activate d.request.addr rt s d.peers {}
  let root := client d boot rt s fee
  have native : Calls.precompile d.request.addr = false := (ready.linked _ (.head _)).native
  have sites : Bundle.sites (plan images declared start root) = d.request.addr :: declared.map Prod.snd := by
    simp [plan,Bundle.sites,root,client,roleItem,peer,Function.comp_def]
  dsimp only
  intro xs ok
  apply (ready.decides xs).mpr
  simp only [eligible,directCalls,rootKeys,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨inputs,keys⟩ := ok
  let calls := invocations xs
  have shape : ∀ i ∈ calls, i.frame.codeAt = i.frame.owner ∧
      i.frame.owner ∈ d.request.addr :: declared.map Prod.snd := by
    intro i mem
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨(inputs v h).1.2,(inputs v h).2⟩
  have localOnly : ∀ i ∈ calls, i.frame.owner ≠ d.request.addr →
      Calls.precompile i.frame.codeAt = false ∧ World.Execution.Coverage.localOnly (start.ledger.code i.frame.codeAt) = true := by
    intro i mem other
    obtain ⟨direct,inside⟩ := shape i mem
    rw [direct]
    obtain ⟨ordinary,member⟩ := localCodes _ ((List.mem_cons.mp inside).resolve_left other)
    rw [matching] at member
    exact ⟨ordinary,List.all_eq_true.mp leaves _ member⟩
  obtain ⟨sep,covers⟩ := PairScope.checked keys
  let scope := PairScope.scope (PairScope.collect ds r w (calls.filter (fun i => i.frame.owner == d.request.addr)))
  have rep : PairHistory.Ready scope slots pairs safe z s :=
    ⟨PairState.Represents.initial exactSlots zero (cert.disjoint z),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < EVM.modulus)⟩
  have link : PairHistory.Linked d.request.addr start.ledger.code rt (PairHistory.Ready scope slots pairs safe) start z :=
    ⟨⟨Creation.activated.1,rep.same Creation.activated.2⟩,rfl,rfl⟩
  obtain ⟨_,_,ran⟩ := Asset.interleaveTotal cert fixed routes providers pins native sep
    (fun i mem => (shape i mem).1)
    (fun i mem owner => covers i (List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr owner⟩)) localOnly link
  apply ofSeries _ ran
  intro i mem
  obtain ⟨⟨⟨⟨val,noFee⟩,keep⟩,direct⟩,site⟩ := inputs i mem
  exact ⟨⟨val,noFee⟩,keep,direct,sites.symm ▸ site⟩

theorem staticAdmission
    (cert : PairCertificate boot rt p ctor slots pairs safe router events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes interfaces targets ds)
    (providers : Remote.Supplies interfaces codes)
    (leaves : codes.all World.Execution.Coverage.localOnly = true)
    (matching : providerCodes ((boot,rt)::others) declared = codes)
    (accepted : ((boot,rt)::others).all (fun i => World.Execution.Coverage.accepts i.2) = true) :
    StaticAdmission boot rt others ctor targets ps c declared ds r w := by
  let images := (boot,rt)::others
  intro live order selected
  have ok := available live accepted
  rw [order,ProjectNetwork.available] at ok
  cases found : locate images (history images ps c)
  · rw [found] at ok; contradiction
  rename_i d
  rw [found] at ok
  obtain ⟨s,fee,created,ready,_⟩ := linked found ok
  refine ⟨d,s,fee,rfl,created,ready,?_⟩
  have tx := located live found
  have addr : d.request.addr = c.addr := congrArg Transaction.target tx
  rw [← addr]
  apply activated cert fixed routes providers leaves matching created ready
  rw [tx,← order]
  intro z initial
  rw [selected z initial]
  simp [roles,Function.comp_def]

/-- Eliminate the dynamic admission premise in the linked audit itself.
Both facts select the unique location and actual constructor result. -/
theorem StaticAdmission.journal {audit : Audit} {xs : List ServiceReplay.Request}
    (admit : StaticAdmission boot rt others ctor targets ps c declared ds r w)
    (prior : Family boot rt others ctor targets ps c declared audit)
    (live : Valid ((boot,rt)::others) ps c) (order : roles ps = declared)
    (selected : Selects ctor targets ps c)
    (pass : eligible ds r w c.addr declared xs = true) :
    ∃ d s fee, locate ((boot,rt)::others) (history ((boot,rt)::others) ps c) = some d ∧
      Creation.run (boot ++ d.tx.input) d.request = .created rt s fee ∧
      let start := Creation.activate d.request.addr rt s d.peers {}
      let root := client d boot rt s fee
      let net := plan ((boot,rt)::others) declared start root
      ∃ qs k, driveJournal start xs = some (qs,k) ∧ ServiceNetwork.Observed net qs k ∧
        audit start root net xs qs k := by
  obtain ⟨d,s,fee,found,made,_,check⟩ := admit live order selected
  obtain ⟨u,t,n,hit,created,_,run⟩ := (prior live order selected).2
  cases Option.some.inj (found.symm.trans hit)
  cases made.symm.trans created
  obtain ⟨qs,k,ran,_,_,observed,_,result⟩ := run xs (check xs pass)
  exact ⟨_,_,_,found,made,qs,k,ran,observed,result⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectSymbolic
