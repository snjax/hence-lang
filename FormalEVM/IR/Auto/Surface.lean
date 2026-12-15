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

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header} {rows : List FixedEntry.Row}
    {d : Endpoint σ} {m : Bucket.Method} {h : Header} {s : Storage.State}
    {i : Input} {j : State} {f : World.Frame} {a : σ}

def params (h : Header) (i : Input) :=
  (List.range h.layout.length).map fun n => read 32 (i.data.drop (4+32*n))

def message (j : State) (f : World.Frame) : Context :=
  ⟨f.sender.val, f.owner.val, j.ledger.state.timestamp.val⟩

def origin : EVM.Frame := ⟨5,[],[]⟩

def entryCost (p : Bucket.Plan) (h : Header) (i : Input) :=
  FixedEntry.charge p h.size i

def Entered (c : Bytes) (p : Bucket.Plan) (h : Header) (pc : Nat)
    (i : Input) (e : Storage.Env) (s : Storage.State) :=
  ReachedFrom origin c i e s (entryCost p h i) ⟨pc,[],[]⟩ s

theorem enter (ok : FixedEntry.Checked c p hs rows) (mem : m ∈ p.methods)
    (gate : Bucket.gate c m.pc h.size (GatedBucket.rejectPC p) = true)
    (hit : Region.sig i = m.tag) (allowed : Region.allowed h.size i)
    (e : Storage.Env) (s : Storage.State) :
    Entered c p h (Bucket.body m.pc h.size) i e s := by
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

def ViewFor (post : Report σ) (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) (rep : σ → Storage.State → Prop) :=
  ∀ j f a, j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    rep a (project j f.owner) →
    (Gate.locked j f.owner → run j f = some (Gate.refusal j f.gas)) ∧
    (¬Gate.locked j f.owner →
      if Region.allowed d.header.size (World.Pure.input f) then
        ∃ cap rev data t, post d a (message j f) (World.Pure.input f) (project j f.owner)
          rev data t ∧ Gate.Tariff j f cap rev data t
      else run j f = if f.gas < FixedEntry.fee p f d.header + 5 then some ⟨j,.exception,0,[]⟩
        else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header + 5),[]⟩)

def BodyFor (post : Report σ) (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) (rep : σ → Storage.State → Prop) (pc : Nat) :=
  ∀ (a : σ) (s : Storage.State) (ctx : Context) (e : Storage.Env) (i : Input),
    rep a s → Entered c p d.header pc i e s →
    ∃ cap rev data t, post d a ctx i s rev data t ∧
      FinishedFrom origin c i e s cap rev data t

theorem certifyFor {post : Report σ} {rep : σ → Storage.State → Prop}
    (ok : FixedEntry.Checked c p hs rows) (header : d.header ∈ hs)
    (mem : m ∈ p.methods) (tag : m.tag = FixedEntry.tag d.header)
    (gate : Bucket.gate c m.pc d.header.size (GatedBucket.rejectPC p) = true)
    (body : BodyFor post c p d rep (Bucket.body m.pc d.header.size)) : ViewFor post c p d rep := by
  intro j f model img native hit repr
  have installed := GatedBucket.installed ok.router
  constructor
  · intro busy
    exact (show Gate.Installed (j.ledger.code f.codeAt) _ from img.symm ▸ installed).run_locked native busy
  intro unlocked
  have free : j.ledger.state.transient f.owner 0 = 0 := by
    exact Classical.byContradiction unlocked
  split
  next allow =>
    have path := enter ok mem gate (hit.trans tag.symm) allow (context j f) (project j f.owner)
    obtain ⟨cap,rev,data,t,agree,done⟩ := body _ _ (message j f) _ _ repr path
    exact ⟨_,_,_,_,agree,installed.tariff img native free done⟩
  next bad =>
    exact ok.malformed img native free header hit bad

abbrev View (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) := ViewFor Agrees c p d
abbrev Body (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) := BodyFor Agrees c p d

theorem certify {rep : σ → Storage.State → Prop}
    (ok : FixedEntry.Checked c p hs rows) (header : d.header ∈ hs)
    (mem : m ∈ p.methods) (tag : m.tag = FixedEntry.tag d.header)
    (gate : Bucket.gate c m.pc d.header.size (GatedBucket.rejectPC p) = true)
    (body : Body c p d rep (Bucket.body m.pc d.header.size)) : View c p d rep :=
  certifyFor ok header mem tag gate body

end FormalEVM.IR.Auto.Surface
