import FormalEVM.IR.Auto.ServiceLiquidityEntry
import FormalEVM.IR.Auto.ServiceAdmissionPath
import FormalEVM.World.Reject

/-! Lift an LP guard tree to the original call. The destination process is
    still at the acquire instruction, so its continuation can use a checked
    acquisition path directly, with the actual journal and remaining gas. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open DSL.Service EVM World.Execution ServiceReplay
open World hiding Bytes
open DSL.Exchange.Full.Liquidity.Term (issuance redemption)
open Exchange (factorySlot)
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 400000

inductive Method where
  | issue | burn

inductive Branch where
  | seed | add | remove
  deriving DecidableEq

def Method.endpoint (issueName burnName : String) (m : Method) : Endpoint :=
  let e := match m with
    | .issue => {issuance with name := issueName}
    | .burn => {redemption with name := burnName}
  ⟨e.name,e.canonical,e.inputs⟩

def Method.fee (l : Layout) : Method → Nat
  | .issue => l.issueGas
  | .burn => l.burnGas

def Method.prefix (q : Bucket.Plan) (hs : List Header) (issueName burnName : String)
    (l : Layout) (m : Method) : Nat :=
  namedCost q hs (m.endpoint issueName burnName) (m.fee l)

def Method.before (l : Layout) : Method → Option Nat
  | .issue => some l.deadline
  | .burn => none

def Method.branch (s : Storage.State) : Method → Branch
  | .issue => if s.current 1 = 0 then .seed else .add
  | .burn => .remove

def Branch.admits (l : Layout) (d : Snapshot) (s : Storage.State) : Branch → Prop
  | .seed => s.current 1 = 0 ∧ passes d l.common ∧ l.minimum ≤ d.input.value ∧
      s.current 0 ≠ 0 ∧ s.current factorySlot ≠ 0
  | .add => s.current 1 ≠ 0 ∧ passes d l.common ∧ passes d l.funded
  | .remove => s.current 1 ≠ 0 ∧ passes d l.redeemed

def Branch.pc (first add remove : Nat) : Branch → Nat
  | .seed => first
  | .add => add
  | .remove => remove

def Branch.stack (shares : Nat) : Branch → List Nat
  | .seed => []
  | _ => [shares]

def Branch.warmed (s : Storage.State) : Branch → Storage.State
  | .seed => ((s.touch 1).touch factorySlot).touch 0
  | _ => s.touch 1

def Branch.target (first add remove : Nat) (s : Storage.State) (b : Branch) :=
  here (b.pc first add remove) (b.stack (s.current 1)) (b.warmed s)

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver : Nat} {hs : List Header} {rs : List Decoder}
  {first add remove bad : Nat} {issueName burnName : String} {l : Layout}
  {prog : Program} {d : Snapshot} {s : Storage.State} {b : Branch}
  {j : State} {f : World.Frame} {p : Process}

private theorem named {name : String} {e model : Entry} (found : prog.method name = some e)
    (types : e.inputs = model.inputs) :
    let a := {model with name := name}
    (⟨a.name,a.canonical,a.inputs⟩ : Endpoint) ∈ prog.endpoints := by
  unfold Program.method at found
  have h : (e.name == name) = true := List.find?_some (p := fun x : Entry => x.name == name) found
  have equality := beq_iff_eq.mp h
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨e,List.mem_of_find?_eq_some found,by simp [DSL.Service.Entry.canonical,equality,types]⟩

private theorem endpoints (matched : linked raw deps l issueName burnName = true)
    (src : Translation raw deps prog) (m : Method) : m.endpoint issueName burnName ∈ prog.endpoints := by
  unfold linked at matched
  rw [translated src] at matched
  simp only [Layout.source,Id.run,pure] at matched
  split at matched <;> try contradiction
  rename_i a ha
  split at matched <;> try contradiction
  rename_i r hr
  iterate 4 split at matched <;> try contradiction
  obtain ⟨_,ta,_,_,tr,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp matched).2
  cases m
  · exact named (model := issuance) ha ta
  · exact named (model := redemption) hr tr

def Method.cut (l : Layout) (first add remove bad : Nat) (d : Snapshot) (s : Storage.State) : Method → Cut
  | .issue => addition l first add bad d s
  | .burn => removal l remove bad d s

private def Reaches (bad first add remove : Nat) (s : Storage.State) (b : Branch)
    (ok : Prop) (z : Cut) : Prop :=
  if ok then z = b.target first add remove s else z.cpu.pc = bad ∧ z.cpu.stack.length ≤ 1022

private theorem classify (m : Method) (h : Header) (s : Storage.State) (d : Snapshot) (l : Layout)
    (first add remove bad : Nat) :
    let b := m.branch s
    let z := m.cut l first add remove bad d s
    Reaches bad first add remove s b (h.accepts d = true ∧ b.admits l d s)
      (if h.accepts d then z else here bad [] s) := by
  cases m <;> simp only [Reaches,Method.branch,Method.cut,addition,removal]
  all_goals
    by_cases hits : h.accepts d = true
    · by_cases zero : s.current 1 = 0 <;>
        simp only [hits,zero,Branch.admits,Branch.target,Branch.pc,Branch.stack,
          Branch.warmed,here,↓reduceIte,true_and] <;> grind
    · simp [hits,here]

/-- All data the downstream acquisition paths need from the entry path.
    In particular projection is taken *after* the SLOADs, before TSTORE. -/
structure Ready (code : Bytes) (j : State) (f : World.Frame) (first add remove : Nat)
    (l : Layout) (h : Header) (b : Branch) (p : Process) : Prop where
  img : image p = code
  cpu : p.cpu = ⟨b.pc first add remove,b.stack ((project j f.owner).current 1),[]⟩
  acquire : Gate.Acquire (image p) p.cpu.pc
  journal : p.journal = patch j f.owner (b.warmed (project j f.owner))
  storage : project p.journal p.env.owner = b.warmed (project j f.owner)
  frame : p.env = {f with gas := p.env.gas}
  snap : snapshot p = snapshot (start j f)
  rw : p.env.readOnly = false
  funded : 105 ≤ p.env.gas
  free : ¬ Gate.locked p.journal p.env.owner
  admitted : h.accepts (snapshot p) = true
  tests : b.admits l (snapshot p) (project j f.owner)
  observed : p.observations = []
  initial : p.returnData = []

variable {h : Header} {live : LP.Scope} {st : DSL.State}

theorem Ready.ledger (r : Ready code j f first add remove l h b p) :
    p.journal.ledger = j.ledger := by
  rw [r.journal]
  cases b <;> exact congrArg (·.ledger) (patch_project j f.owner)

theorem Ready.current (r : Ready code j f first add remove l h b p) :
    (project p.journal p.env.owner).current = (project j f.owner).current := by
  rw [r.storage]
  cases b <;> rfl

theorem Ready.represented (r : Ready code j f first add remove l h b p)
    (rep : Exchange.Represents live (project j f.owner) st) :
    Exchange.Represents live (project p.journal p.env.owner) st :=
  rep.same r.current

theorem Ready.stack (r : Ready code j f first add remove l h b p)
    (rep : Exchange.Represents live (project j f.owner) st) :
    p.cpu = ⟨b.pc first add remove,b.stack (DSL.LP.supply st),[]⟩ := by
  rw [r.cpu,rep.lp.total]

def arrival (j : State) (f : World.Frame) (first add remove : Nat) (b : Branch) (g : Nat) :=
  let z := b.target first add remove (project j f.owner)
  applyStorage (Gate.opened (start j f)) g z.cpu z.ledger

abbrev Continue := Branch → Process → Option World.Execution.Outcome

noncomputable def outcome (j : State) (f : World.Frame) (first add remove : Nat)
    (b : Branch) (g : Nat) (ok : Prop) (k : Continue) : Option World.Execution.Outcome :=
  if Gate.locked j f.owner then some (Gate.refusal j f.gas)
  else if ok then
    if f.readOnly = true ∨ f.gas < 115+g+105 then some ⟨j,.exception,0,[]⟩
    else k b (arrival j f first add remove b g)
  else Gate.rejected j (start j f) (115+g+5)

/-- The exact path cost is tied to the same guarded prefix for every
    starting budget. The continuation is needed only on actual admissions. -/
def Resolved (code : Bytes) (j : State) (f : World.Frame) (first add remove : Nat)
    (l : Layout) (h : Header) (b : Branch) (z : Cut) (cap : Nat) : Prop :=
  ∃ g ≤ cap, (∀ p : Process, image p = code → snapshot p = snapshot (start j f) →
    p.cpu = ⟨5,[],[]⟩ → project p.journal p.env.owner = project j f.owner →
    Gate.Linear p g (applyStorage p g z.cpu z.ledger)) ∧
    ∀ k : Continue, (∀ p, Ready code j f first add remove l h b p → eval j p = k b p) →
      World.Execution.run j f = outcome j f first add remove b g
        (h.accepts (snapshot (start j f)) = true ∧
          b.admits l (snapshot (start j f)) (project j f.owner)) k

private theorem resolveCut {z : Cut} {cap : Nat} (gate : Gate.Installed code bad)
    (lock : Gate.Acquire code (b.pc first add remove))
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (path : WarmPath code (snapshot (start j f)) ⟨5,[],[]⟩ (project j f.owner) z cap)
    (route : Reaches bad first add remove (project j f.owner) b
      (h.accepts (snapshot (start j f)) = true ∧
        b.admits l (snapshot (start j f)) (project j f.owner)) z) :
    Resolved code j f first add remove l h b z cap := by
  subst code
  obtain ⟨g,le,steps⟩ := path
  refine ⟨g,le,steps,?_⟩
  intro k follow
  unfold outcome
  split
  next busy => exact gate.run_locked native busy
  next free =>
    have pre := Gate.Check.opened (p := start j f) gate.gate
      (by change (0:Nat) ≤ 1022; decide) (by simpa [Gate.locked,start] using free)
    have trace := pre.trans (steps (Gate.opened (start j f)) rfl rfl rfl rfl)
    rw [World.Execution.run,native]
    simp only [Bool.false_eq_true,↓reduceIte]
    unfold Reaches at route
    split
    next pass =>
      rw [ite_eq_left pass] at route
      subst z
      let t := arrival j f first add remove b g
      have prefixPath : Gate.Linear (start j f) (115+g) t := trace
      have acq : Gate.Acquire (image t) t.cpu.pc := lock
      have room : t.cpu.stack.length ≤ 1022 := by
        change (b.stack _).length ≤ 1022
        cases b <;> simp [Branch.stack]
      by_cases ro : f.readOnly = true
      · rw [ite_eq_left (Or.inl ro)]
        by_cases short : f.gas < 115+g
        · exact prefixPath.low short j
        · exact (prefixPath.paid (Nat.le_of_not_lt short) j).trans
            (acq.static (p:=t) room ro j)
      have writable := Bool.eq_false_iff.mpr ro
      split
      next low =>
        exact (prefixPath.trans (acq.path_rw (p:=t) room writable)).low (low.resolve_left ro) j
      next enough =>
        have paid := Nat.le_of_not_lt (fun lt => enough (Or.inr lt))
        refine (prefixPath.paid (by change 115+g ≤ f.gas; omega) j).trans (follow t ?_)
        exact ⟨rfl,rfl,acq,rfl,project_patch _ _ _,rfl,rfl,writable,
          by change 105 ≤ f.gas - 115 - g; omega,free,pass.1,pass.2,rfl,rfl⟩
    next refused =>
      rw [ite_eq_right refused] at route
      exact Gate.Deny.linear (q:=applyStorage (Gate.opened (start j f)) g z.cpu z.ledger)
        gate.deny trace (show z.cpu = ⟨bad,z.cpu.stack,z.cpu.memory⟩ by rw [←route.1]) route.2 j

/-- Resolve both selectors with the same layout used to generate the guard paths. -/
abbrev Resolves (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (hs : List Header) (first add remove : Nat)
    (issueName burnName : String) (l : Layout) : Prop :=
  ∀ {prog}, Translation raw deps prog → ∀ m : Method,
    m.endpoint issueName burnName ∈ prog.endpoints ∧
    ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false →
    Region.sig (Pure.input f) = ServiceRoute.tag (m.endpoint issueName burnName) →
    ∃ h ∈ hs, h.matchesSource prog ts (m.endpoint issueName burnName) = true ∧
      h.before = m.before l ∧
      let d := snapshot (start j f)
      let s := project j f.owner
      let bad := GatedBucket.rejectPC q
      Resolved code j f first add remove l h (m.branch s)
        (if h.accepts d then m.cut l first add remove bad d s else here bad [] s)
        (m.prefix q hs issueName burnName l)

theorem Paths.resolve
    (paths : Paths code hs rs first add remove (GatedBucket.rejectPC q) issueName burnName l)
    (a : Decoding raw deps code q ts receiver hs rs)
    (matched : linked raw deps l issueName burnName = true) :
    Resolves raw deps code q ts hs first add remove issueName burnName l := by
  intro prog src m
  have member := endpoints matched src m
  refine ⟨member,?_⟩
  intro j f img native hit
  let d := snapshot (start j f)
  let s := project j f.owner
  let bad := GatedBucket.rejectPC q
  have path : ∃ h ∈ hs, h.matchesSource prog ts (m.endpoint issueName burnName) = true ∧
      h.before = m.before l ∧ WarmPath code d ⟨5,[],[]⟩ s
        (if h.accepts d then m.cut l first add remove bad d s else here bad [] s)
        (m.prefix q hs issueName burnName l) := by
    cases m
    · exact enter a src member d hit paths.issueBound (paths.issue d s)
    · exact enter a src member d hit paths.burnBound (paths.burn d s)
  obtain ⟨h,mem,ok,time,steps⟩ := path
  have lock : Gate.Acquire code ((m.branch s).pc first add remove) := by
    cases m.branch s
    · exact paths.seedLock
    · exact paths.addLock
    · exact paths.removeLock
  exact ⟨h,mem,ok,time,resolveCut (GatedBucket.installed a.admission.router.checked) lock
    img native steps (classify m h s d l first add remove bad)⟩

/-- Dispatch, ABI gates, storage-dependent LP branches and acquisition fee,
    for both methods as named in the parsed program. -/
structure Resolution (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (first add remove : Nat) (issueName burnName : String) : Prop where
  entry : Certificate raw deps code q ts receiver hs rs first add remove issueName burnName
  methods : ∃ l, linked raw deps l issueName burnName = true ∧
    Paths code hs rs first add remove (GatedBucket.rejectPC q) issueName burnName l ∧
    Resolves raw deps code q ts hs first add remove issueName burnName l

theorem Certificate.resolution
    (c : Certificate raw deps code q ts receiver hs rs first add remove issueName burnName) :
    Resolution raw deps code q ts receiver hs rs first add remove issueName burnName := by
  obtain ⟨l,matched,paths⟩ := c.verified
  exact ⟨c,l,matched,paths,paths.resolve c.decoded matched⟩

end FormalEVM.IR.Auto.ServiceLiquidityEntry
