import FormalEVM.IR.Auto.Query

namespace FormalEVM.IR.Auto.FrameProof.Query
open EVM World.Execution DSL.Fixed
set_option maxHeartbeats 1000000

/-- Exact warm-slot sequence of a successful read. Branches can avoid
    SLOADs. The schedule depends only on the entry state and call context,
    never on the gas budget or on a backend-supplied trace of an execution. -/
abbrev Reads (σ : Type) := σ → Context → List Nat

def Receipt (j : State) (f : World.Frame) (Q : WP.Post) :=
  ∃ cost r data t, Q r data t ∧ ∀ gas, run j {f with gas} = charge j f cost r data t gas

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header}
    {rows : List FixedEntry.Row} {labels : List Nat} {tr : Trace}
    {j : State} {f : World.Frame} {h : Header} {pc : Nat} {Q : WP.Post}
    {d : Endpoint σ} {pre : σ → Storage.State → Prop} {slots : Reads σ}

def Priced (j : State) (f : World.Frame) (Q : WP.Post) (limit : Option Nat) :=
  ∃ cost r data t, KernelBudget limit cost ∧ Q r data t ∧
    ∀ gas, run j {f with gas} = charge j f cost r data t gas

theorem complete {cap : Option Nat} (native : World.Calls.precompile f.codeAt = false)
    (entry : Prefix p h pc j f) (body : From j f ⟨pc,[],[]⟩ (project j f.owner) Q cap) :
    Priced j f Q (KernelBudget.plus (some (FixedEntry.fee p f h)) cap) := by
  have path : From j f {} (project j f.owner) Q
      (KernelBudget.plus (some (FixedEntry.fee p f h)) cap) := by
    apply body.prepend (.known (Nat.le_refl _))
    intro gas
    simpa only [patch_project,Nat.add_zero] using entry gas
  obtain ⟨cost,r,data,t,bound,h,proof⟩ := path
  refine ⟨cost,r,data,t,bound,h,?_⟩
  intro gas
  simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
  have ok := proof gas
  rw [patch_project] at ok
  exact ok

/-- The list of reads specifies all changes to the storage access set. No
persistent write, log, refund or incidental warming survives a failed call. -/
def Agrees (slots : Reads σ) (d : Endpoint σ) (a : σ)
    (ctx : Context) (i : Input) (s : Storage.State) : WP.Post :=
  fun rev data t =>
    let out := d.admit a ctx (Surface.params d.header i)
    if rev then data = [] ∧ t = s ∧ out = .fail
    else ∃ x, x < modulus ∧ data = write 32 x ∧
      t = (slots a ctx).foldl Storage.State.touch s ∧ out = .done {state := a, values := [x]}

def Implements (pre : σ → Storage.State → Prop) (slots : Reads σ)
    (d : Endpoint σ) (tr : Trace) :=
  ∀ (j : State) (f : World.Frame) (a : σ) (s : Storage.State), pre a s →
    tr.eval (WP.words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val s
      (Agrees slots d a (Surface.message j f) (World.Pure.input f) s) [] s

def Linked (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (slots : Reads σ) (d : Endpoint σ) :=
  ∀ (j : State) (f : World.Frame) a, j.ledger.code f.codeAt = c →
    World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    pre a (project j f.owner) →
    (Gate.locked j f.owner → run j f = some (Gate.refusal j f.gas)) ∧
    (¬Gate.locked j f.owner →
      if Region.allowed d.header.size (World.Pure.input f) then
        Receipt j f (Agrees slots d a (Surface.message j f) (World.Pure.input f) (project j f.owner))
      else run j f = if f.gas < FixedEntry.fee p f d.header + 5 then some ⟨j,.exception,0,[]⟩
        else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header + 5),[]⟩)

def check (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (tr : Trace) :=
  p.methods.any fun m =>
    decide (m.tag = tag) && Bucket.gate c m.pc size (GatedBucket.rejectPC p) &&
    tr.check c labels (Bucket.body m.pc size)

theorem link {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : check c p labels tag d.header.size tr = true)
    (model : Implements pre slots d tr) : Linked c p pre slots d := by
  simp only [check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨m,member,⟨eq,gate⟩,valid⟩ := code
  intro j f a img native hit rep
  have installed := GatedBucket.installed ok.router
  constructor
  · intro busy
    exact (show Gate.Installed (j.ledger.code f.codeAt) _ from img.symm ▸ installed).run_locked native busy
  intro unlocked
  have free : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction unlocked
  split
  next allow =>
    have route := dispatch ok img free member gate (hit.trans (sig.trans eq.symm)) allow
    obtain ⟨cost,r,data,t,_,post,execution⟩ :=
      complete native route (Trace.sound img scan valid (model j f a _ rep))
    exact ⟨cost,r,data,t,post,execution⟩
  next bad => exact ok.malformed img native free mem hit bad

end FormalEVM.IR.Auto.FrameProof.Query
