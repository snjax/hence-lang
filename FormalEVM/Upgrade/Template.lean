import FormalEVM.Upgrade.Third.Migration
import FormalEVM.Upgrade.Proxy.Migration

/- A closed family of Quota deployments. The client selects the migration
   schedule and the four addresses. No client-supplied implementation or
   selector is trusted. Rendering and packaging are outside this module. -/
namespace FormalEVM.Upgrade.Template
open World World.Calls World.Execution World.Examples.Quota
open Third (Request Hits)
set_option maxRecDepth 6000

inductive Schedule where
  | spending
  | reporting
  deriving DecidableEq, Repr

structure Plan where
  schedule : Schedule
  creator : Address
  proxy : Address
  impl : Proxy.Addresses

def Plan.valid (p : Plan) : Bool :=
  let addresses := [p.creator,p.proxy,p.impl.first,p.impl.second]
  addresses.all (fun a => 10 < a.val) && addresses.Nodup

theorem destinations {p : Plan} (ok : p.valid = true) : Proxy.Destinations p.impl p.proxy := by
  simp [Plan.valid] at ok
  constructor
  · exact Ne.symm ok.2.2.1.1
  · exact Ne.symm ok.2.2.1.2
  · exact ok.2.2.2
  all_goals simp [precompile]; omega

/-- These entries reference the checked declarations in Quota,
    QuotaRebase and QuotaReport via Third.Request.methodOf. -/
def Schedule.entries : Schedule → List Request
  | .spending => [.legacy .setLimit,.legacy .upgrade,.legacy .consume,.legacy .available]
  | .reporting => [.legacy .setLimit,.legacy .upgrade,.legacy .consume,.legacy .available,
      .rebase,.report]

def Schedule.phases : Schedule → List (List Request)
  | .spending => [[.legacy .setLimit,.legacy .upgrade,.legacy .available],
      [.legacy .consume,.legacy .available]]
  | .reporting => [[.legacy .setLimit,.legacy .upgrade,.legacy .available],
      [.legacy .consume,.legacy .available,.rebase],
      [.legacy .consume,.legacy .available,.report]]

def Schedule.live (policy : Schedule) (s : DSL.State) (b : Bool) : List Request :=
  let index := if b then 2 else if s version = 1 then 0 else 1
  (policy.phases[index]?).getD []

theorem declared (policy : Schedule) :
    policy.entries.map (·.methodOf.toSignature) =
      (protocol.abi.functions ++ if policy = .reporting then
        Third.migration.abi.functions ++ Third.reporting.abi.functions.drop 2 else []) ∧
    (policy.entries.map (·.id)).Nodup ∧
    (∀ r, r ∈ policy.phases.flatten ↔ r ∈ policy.entries) := by
  constructor
  · cases policy <;> rfl
  constructor
  · cases policy <;> decide +kernel
  · intro r
    cases policy <;> simp [Schedule.entries,Schedule.phases] <;> grind

structure FunctionInfo where
  name : String
  inputs : List String
  outputs : List String
  mutability : String
  selector : Nat
  deriving DecidableEq, Repr

def describe (r : Request) : FunctionInfo :=
  let sig := r.methodOf.toSignature
  let mode := match sig.mutability with
    | .pure => "pure"
    | .view => "view"
    | .nonpayable => "nonpayable"
  ⟨sig.name, sig.inputs.map DSL.Ty.abi,
   if sig.output = .unit then [] else [sig.output.abi], mode, r.id⟩

structure LayoutInfo where
  route : Nat
  administrator : Nat
  grant : Nat
  debit : Nat
  stride : Nat
  marker : Option Nat
  scale : Option Nat
  deriving DecidableEq, Repr

def Schedule.storage (policy : Schedule) : LayoutInfo :=
  ⟨(slot .tag).val,(slot .administrator).val,(slot (.ceiling 0)).val,(slot (.spent 0)).val,
    (slot (.spent 1)).val - (slot (.spent 0)).val,
    if policy = .reporting then some (2^160) else none,
    if policy = .reporting then some 1000 else none⟩

theorem locations (policy : Schedule) (u : Address) :
    let info := policy.storage
    info.route = (slot .tag).val ∧ info.administrator = (slot .administrator).val ∧
    info.grant + info.stride*u.val = (slot (.ceiling u)).val ∧
    info.debit + info.stride*u.val = (slot (.spent u)).val := ⟨rfl,rfl,rfl,rfl⟩

theorem migrated {st : EVM.Storage.State} {s : DSL.State} (rep : Third.ReportRep st s)
    (u : Address) :
    let info := Schedule.reporting.storage
    let scale := info.scale.getD 0
    st.current info.administrator = info.marker.getD 0 + s admin ∧
    s (Third.reported u.val) = st.current (info.debit + info.stride*u.val)*scale ∧
    s (Third.remaining u.val)*scale + s (Third.reported u.val) =
      st.current (info.grant + info.stride*u.val)*scale :=
  ⟨rep.marked,rep.spent u,rep.grant u⟩

def Schedule.image : Schedule → Bytes
  | .spending => Second.code
  | .reporting => Third.code

def Schedule.init : Schedule → Bytes
  | .spending => Second.init
  | .reporting => Third.init

structure Artifact where
  destination : Address
  init : Bytes
  runtime : Bytes
  required : Nat
  deriving DecidableEq, Repr

def artifact (creator addr : Address) (init runtime : Bytes) : Artifact :=
  ⟨addr,init,runtime,Proxy.required runtime creator addr⟩

def Plan.images (p : Plan) : List Artifact :=
  [artifact p.creator p.impl.first Upgrade.init Upgrade.code,
   artifact p.creator p.impl.second p.schedule.init p.schedule.image,
   artifact p.creator p.proxy p.impl.creation p.impl.runtime]

def Plan.launch (p : Plan) :=
  Proxy.launchCode p.schedule.init p.schedule.image p.impl p.creator p.proxy

/-- Execute the three supplied initcodes in order with their listed gas,
    prior to any requests. Failed or incomplete installations do not launch. -/
def install (creator : Address) (l : Ledger Accounts) : List Artifact → Option State
  | [first,second,proxy] => do
    if !(Proxy.vacant l first.destination && Proxy.vacant l second.destination &&
        Proxy.vacant l proxy.destination) then return ← none
    let l ← Proxy.create first.init creator first.destination first.required l
    let l ← Proxy.create second.init creator second.destination second.required l
    let l ← Proxy.create proxy.init creator proxy.destination proxy.required l
    return Proxy.start l
  | _ => none

theorem installs (p : Plan) (l : Ledger Accounts) :
    install p.creator l p.images = p.launch l := rfl

def Plan.History (p : Plan) (j : State) : Prop :=
  match p.schedule with
  | .spending => Proxy.History p.impl p.proxy p.creator j
  | .reporting => Third.History p.impl p.proxy p.creator j

def Plan.Ready (p : Plan) (j : State) (f : Frame) (s : DSL.State) (b : Bool) : Prop :=
  match p.schedule with
  | .spending => b = false ∧ Proxy.Ready p.impl j f p.creator s
  | .reporting => Third.Ready p.impl j f p.creator s b

variable {p : Plan} {j : State} {f : Frame} {s : DSL.State} {b : Bool} {a : Outcome}
  {r : Request}

theorem launched (ok : p.valid = true) (l : Ledger Accounts)
    (vacant1 : Proxy.vacant l p.impl.first) (vacant2 : Proxy.vacant l p.impl.second)
    (vacantProxy : Proxy.vacant l p.proxy) :
    ∃ j, p.launch l = some j ∧ p.History j ∧
      Proxy.Linked p.impl j p.proxy p.schedule.image ∧
      Represents (project j p.proxy) (genesis p.creator) ∧
      (∀ u, u ≠ p.proxy → u ≠ p.impl.first → u ≠ p.impl.second →
        j.ledger.code u = l.code u ∧ j.ledger.state.current u = l.state.current u) := by
  have h := destinations ok
  unfold Plan.History Plan.launch
  cases p.schedule with
  | spending =>
    obtain ⟨j,eq,live,rep,others⟩ := Proxy.launched _ p.creator _ _ h vacant1 vacant2 vacantProxy
    exact ⟨j,eq,.deployed h vacant1 vacant2 vacantProxy eq,live.toLinked,rep,others⟩
  | reporting =>
    obtain ⟨j,eq,live,rep,others⟩ := Third.launched _ p.creator _ _ h vacant1 vacant2 vacantProxy
    exact ⟨j,eq,.deployed h vacant1 vacant2 vacantProxy eq,live.toLinked,rep,others⟩

theorem ready (story : p.History j) (owner : f.owner = p.proxy) (active : f.codeAt = f.owner) :
    ∃ s b, p.Ready j f s b := by
  unfold Plan.History at story
  unfold Plan.Ready
  cases eq : p.schedule
  · rw [eq,← owner] at story
    obtain ⟨s,h⟩ := Proxy.Live.ready (Proxy.History.live story) active
    exact ⟨s,false,rfl,h⟩
  · rw [eq,← owner] at story
    exact Third.Live.ready (Third.History.live story) active

theorem continued (story : p.History j) (owner : f.owner = p.proxy)
    (active : f.codeAt = f.owner) (trace : Execution.run j f = some a) : p.History a.pending := by
  unfold Plan.History at *
  cases h : p.schedule <;> rw [h] at story <;> exact .call story owner active trace

private theorem spendingLive {m : Method} {e : EVM.Storage.Env} {i : EVM.Input}
    (ok : Allowed s e i m) : .legacy m ∈ Schedule.spending.live s false := by
  by_cases one : s version = 1 <;> cases m <;>
    simp [Schedule.live, Schedule.phases, one, Allowed] at * <;> omega

private theorem reportingLive {e : EVM.Storage.Env} {i : EVM.Input}
    (h : Third.Valid p.creator s b) (ok : Third.Permitted s b i e r) :
    r ∈ Schedule.reporting.live s b := by
  have active := h.active
  by_cases one : s version = 1 <;> cases b <;> cases r
  all_goals first | rename_i m; cases m | skip
  all_goals simp [Schedule.live, Schedule.phases, one, Third.Permitted, Allowed] at * <;> omega

def Plan.Processed (p : Plan) (j : State) (f : Frame) (s : DSL.State) (b : Bool) : Prop :=
  (∃ a, Execution.run j f = some a) ∧
  (∀ a, Execution.run j f = some a → a.exit.success = false → a.pending = j) ∧
  (∀ a, Execution.run j f = some a → a.exit.success = true →
    ∃ r post, r ∈ p.schedule.live s b ∧
      Third.Applied p.creator s b (Pure.input f) (Execution.context j f)
        (Proxy.localState j f) r post ∧ a.pending = Proxy.committed p.impl j f post ∧
      a.exit = .returned (Third.bytes s (Pure.input f) r))

/-- Arbitrary calldata, static mode, call depth and gas. A successful call is a
    source-level step in the current ABI phase. Every failure rolls back. -/
theorem processed (h : p.Ready j f s b) : p.Processed j f s b := by
  unfold Plan.Ready at h
  unfold Plan.Processed
  cases eq : p.schedule <;> rw [eq] at h
  · obtain ⟨rfl,h⟩ := h
    refine ⟨⟨_,Proxy.run h⟩,fun _ trace fail => h.rollback trace fail,?_⟩
    intro a trace ok
    obtain ⟨m,post,done,pending,receipt⟩ := h.applied trace ok
    exact ⟨.legacy m,post,spendingLive done.allowed,
      ⟨done.hit,done.allowed,⟨done.admission,by simp⟩,⟨done.reach,by simp [Third.flagAfter]⟩,
        done.model,done.logs,done.frame⟩,pending,receipt⟩
  · refine ⟨⟨_,h.run⟩,fun _ trace fail => h.rollback trace fail,?_⟩
    intro a trace ok
    obtain ⟨r,post,done,pending,receipt⟩ := h.applied trace ok
    exact ⟨r,post,reportingLive h.valid done.allowed,done,pending,receipt⟩

def Plan.Access (j : State) (f : Frame) (s : DSL.State) (b : Bool) (r : Request) : Prop :=
  ∃ need, ∀ gas, (∃ a, Execution.run j {f with gas} = some a ∧ a.exit.success = true) ↔
    Third.Permitted s b (Pure.input f) (Execution.context j f) r ∧
      j.depth < 1024 ∧ need ≤ gas

theorem available (h : p.Ready j f s b) (member : r ∈ p.schedule.entries)
    (hit : Hits r (Pure.input f)) : Plan.Access j f s b r := by
  unfold Plan.Ready at h
  cases eq : p.schedule <;> rw [eq] at h member
  · obtain ⟨rfl,h⟩ := h
    cases r with
    | legacy m => exact h.available (Third.legacy_iff.mp hit)
    | _ => simp [Schedule.entries] at member
  · exact h.available hit

structure Certificate (p : Plan) : Prop where
  valid : p.valid = true
  deployment : ∀ l, install p.creator l p.images = p.launch l
  deploy : ∀ l, Proxy.vacant l p.impl.first → Proxy.vacant l p.impl.second →
    Proxy.vacant l p.proxy →
    ∃ j, p.launch l = some j ∧ p.History j ∧
      Proxy.Linked p.impl j p.proxy p.schedule.image ∧
      Represents (project j p.proxy) (genesis p.creator) ∧
      (∀ u, u ≠ p.proxy → u ≠ p.impl.first → u ≠ p.impl.second →
        j.ledger.code u = l.code u ∧ j.ledger.state.current u = l.state.current u)
  step : ∀ {j f}, p.History j → f.owner = p.proxy → f.codeAt = f.owner →
    ∃ s b, p.Ready j f s b ∧ p.Processed j f s b ∧
      (∀ r, r ∈ p.schedule.entries → Hits r (Pure.input f) → Plan.Access j f s b r) ∧
      (∀ a, Execution.run j f = some a → p.History a.pending)

theorem certified (ok : p.valid = true) : Certificate p := by
  refine ⟨ok,installs p,launched ok,?_⟩
  intro j f story owner active
  obtain ⟨s,b,h⟩ := ready story owner active
  exact ⟨s,b,h,processed h,fun _ => available h,fun _ => continued story owner active⟩

end FormalEVM.Upgrade.Template
