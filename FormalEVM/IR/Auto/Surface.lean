import FormalEVM.IR.FixedEntry
import FormalEVM.DSL.Fixed.Protocol
import FormalEVM.World.GatedStorage
import FormalEVM.IR.WordReturn

/-! A cut-point for the bytecode lifter. Each view can be discharged in
isolation. Its proof is plugged into the verified dispatcher, gas and
transient gate once, independently of the number of methods. -/
namespace FormalEVM.IR.Auto.Surface
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 1000000

variable {guarded : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header} {rows : List FixedEntry.Row}
    {d : Endpoint σ} {m : Bucket.Method} {h : Header} {s : Storage.State}
    {i : Input} {j : State} {f : World.Frame} {a : σ}

def params (h : Header) (i : Input) :=
  (List.range h.layout.length).map fun n => read 32 (i.data.drop (4+32*n))

def message (j : State) (f : World.Frame) : Context :=
  ⟨f.sender.val, f.owner.val, j.ledger.state.timestamp.val⟩

def origin (guarded : Bool := true) : EVM.Frame := ⟨GatedBucket.startPC guarded,[],[]⟩

/-- Only a gated entry promises a particular refusal on a busy frame.
    Users of a direct entry must establish that the frame is free. -/
def OnBusy (guarded : Bool) (j : State) (f : World.Frame) : Prop :=
  if guarded then (Gate.locked j f.owner → run j f = some (Gate.refusal j f.gas)) else True

theorem onBusy (ok : FixedEntry.Checked c p hs rows guarded)
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false) :
    OnBusy guarded j f := by
  cases guarded
  · trivial
  · have installed := GatedBucket.installed ok.router
    rw [←img] at installed
    exact fun busy => installed.run_locked native busy

theorem tariff {cap : Nat} {rev : Bool} {data : Bytes}
    (ok : FixedEntry.Checked c p hs rows guarded)
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (path : FinishedFrom (origin guarded) c (World.Pure.input f) (context j f)
      (project j f.owner) cap rev data s) :
    Gate.Tariff j f (GatedBucket.gateFee guarded + cap) rev data s := by
  cases guarded
  · rw [show GatedBucket.gateFee false = 0 from rfl, Nat.zero_add]
    obtain ⟨cost,need,price,bound,all⟩ := path
    refine ⟨cost,need,price,bound,fun gas => ?_⟩
    have eq : localRun j {f with gas} = if gas < need then (.exception,project j f.owner)
        else (.done rev data (gas-cost),s) := by
      change Storage.run (j.ledger.code f.codeAt) (World.Pure.input f)
        (context j f) gas (project j f.owner) = _
      rw [img,Storage.run]
      exact all gas
    exact (of_storage (f := {f with gas}) native eq
      (by split <;> simp [observe,World.Pure.observed])).1
  · exact (GatedBucket.installed ok.router).tariff img native free path

def entryCost (p : Bucket.Plan) (h : Header) (i : Input) :=
  FixedEntry.charge p h.size i

def Entered (c : Bytes) (p : Bucket.Plan) (h : Header) (pc : Nat)
    (i : Input) (e : Storage.Env) (s : Storage.State) (guarded : Bool := true) :=
  ReachedFrom (origin guarded) c i e s (entryCost p h i) ⟨pc,[],[]⟩ s

theorem enter (ok : FixedEntry.Checked c p hs rows guarded) (mem : m ∈ p.methods)
    (gate : Bucket.gate c m.pc h.size (GatedBucket.rejectPC p guarded) = true)
    (hit : Region.sig i = m.tag) (allowed : Region.allowed h.size i)
    (e : Storage.Env) (s : Storage.State) :
    Entered c p h (Bucket.body m.pc h.size) i e s guarded := by
  have path := ok.allowedPath (h := h) mem hit gate allowed
  exact ReachedFrom.start (Storage.Path.ofPure path) (Nat.le_refl _)

/-- Successful reads have exactly one return word and no logs or effects
apart from warming the slot read. A DSL refusal rolls back even that touch. -/
def Agrees (d : Endpoint σ) (a : σ) (ctx : Context) (i : Input) (s : Storage.State)
    (rev : Bool) (data : Bytes) (t : Storage.State) :=
  (rev = true ∧ data = [] ∧ t = s ∧ d.admit a ctx (params d.header i) = .fail) ∨
  (∃ x k, rev = false ∧ data = write 32 x ∧ t = s.touch k ∧
    d.admit a ctx (params d.header i) = .done {state := a, values := [x]})

abbrev Report (σ : Type) :=
  Endpoint σ → σ → Context → Input → Storage.State → Bool → Bytes → Storage.State → Prop

def ViewFor (post : Report σ) (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) (rep : σ → Storage.State → Prop) (guarded : Bool := true) :=
  ∀ j f a, j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    rep a (project j f.owner) →
    OnBusy guarded j f ∧
    (¬Gate.locked j f.owner →
      if Region.allowed d.header.size (World.Pure.input f) then
        ∃ cap rev data t, post d a (message j f) (World.Pure.input f) (project j f.owner)
          rev data t ∧ Gate.Tariff j f cap rev data t
      else run j f = if f.gas < FixedEntry.fee p f d.header guarded + 5 then some ⟨j,.exception,0,[]⟩
        else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header guarded + 5),[]⟩)

def BodyFor (post : Report σ) (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) (rep : σ → Storage.State → Prop) (pc : Nat) (guarded : Bool := true) :=
  ∀ (a : σ) (s : Storage.State) (ctx : Context) (e : Storage.Env) (i : Input),
    rep a s → Entered c p d.header pc i e s guarded →
    ∃ cap rev data t, post d a ctx i s rev data t ∧
      FinishedFrom (origin guarded) c i e s cap rev data t

theorem certifyFor {post : Report σ} {rep : σ → Storage.State → Prop}
    (ok : FixedEntry.Checked c p hs rows guarded) (header : d.header ∈ hs)
    (mem : m ∈ p.methods) (tag : m.tag = FixedEntry.tag d.header)
    (gate : Bucket.gate c m.pc d.header.size (GatedBucket.rejectPC p guarded) = true)
    (body : BodyFor post c p d rep (Bucket.body m.pc d.header.size) guarded) : ViewFor post c p d rep guarded := by
  intro j f model img native hit repr
  refine ⟨onBusy ok img native,?_⟩
  intro unlocked
  have free : j.ledger.state.transient f.owner 0 = 0 := by
    exact Classical.byContradiction unlocked
  split
  next allow =>
    have path := enter ok mem gate (hit.trans tag.symm) allow (context j f) (project j f.owner)
    obtain ⟨cap,rev,data,t,agree,done⟩ := body _ _ (message j f) _ _ repr path
    exact ⟨_,_,_,_,agree,tariff ok img native free done⟩
  next bad =>
    exact ok.malformed img native free header hit bad

abbrev View (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ)
    (rep : σ → Storage.State → Prop) (guarded : Bool := true) := ViewFor Agrees c p d rep guarded
abbrev Body (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ)
    (rep : σ → Storage.State → Prop) (pc : Nat) (guarded : Bool := true) := BodyFor Agrees c p d rep pc guarded

theorem certify {rep : σ → Storage.State → Prop}
    (ok : FixedEntry.Checked c p hs rows guarded) (header : d.header ∈ hs)
    (mem : m ∈ p.methods) (tag : m.tag = FixedEntry.tag d.header)
    (gate : Bucket.gate c m.pc d.header.size (GatedBucket.rejectPC p guarded) = true)
    (body : Body c p d rep (Bucket.body m.pc d.header.size) guarded) : View c p d rep guarded :=
  certifyFor ok header mem tag gate body

end FormalEVM.IR.Auto.Surface
