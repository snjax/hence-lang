import FormalEVM.IR.Auto.StaticEffect
import FormalEVM.IR.Auto.Surface

namespace FormalEVM.IR.Auto.FrameProof
open World.Execution EVM DSL.Fixed
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {gated : Bool} {ack : Bool} {denial : EVM.Bytes} {j : State} {f : World.Frame} {Q : LocalPost} {c : Bytes}
    {p : Bucket.Plan} {h : Header} {m : Bucket.Method} {hs : List Header}
    {rows : List FixedEntry.Row} {pc : Nat} {labels : List Nat} {tr : FrameProof.Flow}

def Receipt (j : State) (f : World.Frame) (Q : LocalPost) (ack : Bool := false) (denial : EVM.Bytes := []) :=
  ∃ cost need rev t, cost ≤ need ∧ Q rev t ∧ ∀ gas,
    run j {f with gas} = result j (patch j f.owner t) rev cost need gas ack denial

theorem complete (native : World.Calls.precompile f.codeAt = false)
    (suffix : Suffix j f {} j (observeLocal j f Q) ack denial) : Receipt j f Q ack denial := by
  obtain ⟨cost,need,rev,k,price,⟨t,rfl,h⟩,proof⟩ := suffix
  refine ⟨cost,need,rev,t,price,h,?_⟩
  intro gas
  simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
  exact proof gas

def Prefix (p : Bucket.Plan) (h : Header) (pc : Nat) (j : State) (f : World.Frame)
    (extra : Nat := 0) (gated : Bool := true) :=
  let fee := FixedEntry.fee p f h gated + extra
  ∀ gas, Gate.Linear (proc f {} j gas) fee (proc f ⟨pc,[],[]⟩ j (gas-fee))

theorem dispatch (ok : FixedEntry.Checked c p hs rows gated)
    (img : j.ledger.code f.codeAt = c) (free : j.ledger.state.transient f.owner 0 = 0)
    (mem : m ∈ p.methods) (gate : FixedEntry.gate gated c p m h.size = true)
    (hit : Region.sig (World.Pure.input f) = m.tag) (allow : Region.allowed h.size (World.Pure.input f)) :
    Prefix p h (Bucket.body m.pc h.size) j f 0 gated := by
  have path := ok.allowedPath (h := h) mem hit gate allow
  intro gas
  exact GatedBucket.prependAt (f := {f with gas}) ok.router img free path

theorem Prefix.violation {extra : Nat} (path : Prefix p h pc j f extra gated)
    (lock : Gate.Acquire (j.ledger.code f.codeAt) pc)
    (native : World.Calls.precompile f.codeAt = false) (ro : f.readOnly = true) :
    run j f = some ⟨j,.exception,0,[]⟩ := by
  simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
  change eval j (proc f {} j f.gas) = _
  by_cases low : f.gas < FixedEntry.fee p f h gated + extra
  · exact (path f.gas).low low j
  rw [(path f.gas).paid (Nat.le_of_not_gt low)]
  exact Gate.Acquire.static (p := proc f ⟨pc,[],[]⟩ j (f.gas - (FixedEntry.fee p f h gated + extra))) lock (by simp [proc]) ro j

theorem Prefix.acquire {extra : Nat} (path : Prefix p h pc j f extra gated)
    (lock : Gate.Acquire (j.ledger.code f.codeAt) pc)
    (native : World.Calls.precompile f.codeAt = false) (rw : f.readOnly = false)
    (tail : At j f (pc+4) [] (project j f.owner) Q true ack denial) : Receipt j f Q ack denial := by
  apply complete native
  apply Suffix.straight _ path
  simp only [At, inside, ite_true] at tail
  have eq : patch (writeTransient j f.owner 0 1) f.owner (project j f.owner) =
      writeTransient j f.owner 0 1 := patch_project (writeTransient j f.owner 0 1) f.owner
  rw [eq] at tail
  apply Suffix.straight (cost := 105) tail
  intro gas
  exact Gate.Acquire.path_rw (p := proc f ⟨pc,[],[]⟩ j gas) lock (by simp [proc]) rw

/-- The probe preserves the static-call exception even if the path performs
    no persistent writes. It is only used after a successful zero-slot check. -/
theorem Prefix.staticProbe {extra : Nat} (path : Prefix p h pc j f extra gated)
    (lock : Gate.Release (j.ledger.code f.codeAt) pc)
    (native : World.Calls.precompile f.codeAt = false) (ro : f.readOnly = true) :
    run j f = some ⟨j,.exception,0,[]⟩ := by
  simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
  change eval j (proc f {} j f.gas) = _
  by_cases low : f.gas < FixedEntry.fee p f h gated + extra
  · exact (path f.gas).low low j
  rw [(path f.gas).paid (Nat.le_of_not_gt low)]
  exact Gate.Release.static (p := proc f ⟨pc,[],[]⟩ j (f.gas - (FixedEntry.fee p f h gated + extra))) lock (by simp [proc]) ro j

theorem Prefix.probe {extra : Nat} (path : Prefix p h pc j f extra gated)
    (probe : Gate.Release (j.ledger.code f.codeAt) pc)
    (native : World.Calls.precompile f.codeAt = false) (rw : f.readOnly = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (tail : At j f (pc+3) [] (project j f.owner) Q false ack denial) : Receipt j f Q ack denial := by
  apply complete native
  apply Suffix.straight _ path
  simp only [At,inside,Bool.false_eq_true,ite_false,idleSlot free,patch_project] at tail
  apply Suffix.straight (cost := 104) tail
  intro gas
  have step := Gate.Release.path_rw (p := proc f ⟨pc,[],[]⟩ j gas) probe (by simp [proc]) rw
  simp only [Gate.release,Gate.write,World.Execution.next,proc,idleSlot free] at step
  exact step

def guards (c : Bytes) (pc : Nat) :=
  Region.sees c pc [.lit 1 1,.op 95,.op 93]

theorem acquireOf (ok : guards c pc = true) : Gate.Acquire c pc := by
  simp only [guards,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2.1,ok.2.2⟩


variable {σ : Type} {d : Endpoint σ} {encode : σ → List Nat}

def overlay (ws : List Nat) (fallback : Nat → Nat) : Nat → Nat :=
  fun k => ws[k]?.getD (fallback k)

def Fits (encode : σ → List Nat) (a : σ) (s : Storage.State) :=
  s.current = overlay (encode a) s.current

/-- The successful state is exactly the encoding of the DSL result, with
every unused word unchanged. Empty failure restores the complete journal. -/
def Agrees (encode : σ → List Nat) (d : Endpoint σ) (a : σ)
    (ctx : Context) (i : Input) (s : Storage.State) : LocalPost :=
  fun rev t =>
    let out := d.admit a ctx (Surface.params d.header i)
    if rev then t = s ∧ out = .fail
    else ∃ b, out = .done {state := b} ∧ t.logs = s.logs ∧
      t.current = overlay (encode b) s.current

/-- A local action specifies its incoming storage representation and its
postcondition. Dispatch, all-gas receipts and the transient guard are shared. -/
abbrev PostFor (σ : Type) := Endpoint σ → σ → Context → Input → Storage.State → LocalPost

def ImplementsPost (pre : σ → Storage.State → Prop) (post : PostFor σ)
    (d : Endpoint σ) (tr : FrameProof.Flow) :=
  ∀ (j : State) (f : World.Frame) (a : σ) (s : Storage.State), pre a s →
    tr.eval (WP.words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val s
      (post d a (Surface.message j f) (World.Pure.input f) s) [] s

def LinkedPost (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop) (post : PostFor σ)
    (d : Endpoint σ) :=
  ∀ (j : State) (f : World.Frame) a, j.ledger.code f.codeAt = c →
    World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    pre a (project j f.owner) →
    (Gate.locked j f.owner → World.Execution.run j f = some (Gate.refusal j f.gas)) ∧
    (¬Gate.locked j f.owner →
      if Region.allowed d.header.size (World.Pure.input f) then
        if f.readOnly then World.Execution.run j f = some ⟨j,.exception,0,[]⟩
        else Receipt j f (post d a (Surface.message j f) (World.Pure.input f) (project j f.owner))
      else World.Execution.run j f = if f.gas < FixedEntry.fee p f d.header + 5 then some ⟨j,.exception,0,[]⟩
        else some ⟨j,.reverted [],f.gas - (FixedEntry.fee p f d.header + 5),[]⟩)

theorem Prefix.direct {extra : Nat} (path : Prefix p h pc j f extra gated)
    (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (tail : At j f pc [] (project j f.owner) Q false ack) : Receipt j f Q ack := by
  apply complete native
  apply Suffix.straight _ path
  simpa only [At,inside,Bool.false_eq_true,ite_false,idleSlot free,patch_project] using tail

/-- A local action may acquire the lock, probe a free slot, or start
directly when a checked instruction forces an exception in static frames. -/
def Flow.guarded (tr : FrameProof.Flow) (c : Bytes) (labels : List Nat) (ack : Bool) (pc : Nat) :=
  (guards c pc && tr.check c labels true ack (pc+4)) ||
  (Region.sees c pc [.op 95,.op 95,.op 93] && tr.check c labels false ack (pc+3)) ||
  (tr.forcesWrite && tr.check c labels false ack pc)

theorem Prefix.guarded {extra : Nat} (path : Prefix p h pc j f extra gated)
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0) (scan : jumpdests c = labels)
    (mode : tr.guarded c labels ack pc = true)
    (model : Models j f Q tr [] (project j f.owner)) :
    if f.readOnly then run j f = some ⟨j,.exception,0,[]⟩ else Receipt j f Q ack := by
  simp only [Flow.guarded,Bool.or_eq_true,Bool.and_eq_true] at mode
  rcases mode with (⟨lock,valid⟩ | ⟨probe,valid⟩) | ⟨forced,valid⟩
  · have acq := acquireOf lock
    rw [← img] at acq
    cases ro : f.readOnly
    · exact path.acquire acq native ro (Flow.sound img scan free ro valid model)
    · exact path.violation acq native ro
  · have zero : Gate.Release c pc := by
      simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at probe
      exact ⟨probe.1,probe.2.1,probe.2.2⟩
    rw [← img] at zero
    cases ro : f.readOnly
    · exact path.probe zero native ro free (Flow.sound img scan free ro valid model)
    · exact path.staticProbe zero native ro
  · cases ro : f.readOnly
    · exact path.direct native free (Flow.sound img scan free ro valid model)
    · simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
      change eval j (proc f {} j f.gas) = _
      by_cases low : f.gas < FixedEntry.fee p f h gated + extra
      · exact (path f.gas).low low j
      rw [(path f.gas).paid (Nat.le_of_not_gt low)]
      exact Flow.staticFault img scan ro valid model forced _

def check (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (tr : FrameProof.Flow) :=
  p.methods.any fun m =>
    let atPC := Bucket.body m.pc size
    decide (m.tag = tag) && Bucket.gate c m.pc size (GatedBucket.rejectPC p) &&
    tr.guarded c labels false atPC

theorem linkPost {pre : σ → Storage.State → Prop} {post : PostFor σ}
    {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : check c p labels tag d.header.size tr = true)
    (model : ImplementsPost pre post d tr) : LinkedPost c p pre post d := by
  simp only [check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨m,member,⟨eq,gate⟩,mode⟩ := code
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
    exact route.guarded img native free scan mode (model j f a _ rep)
  next bad => exact ok.malformed img native free mem hit bad

def Implements (encode : σ → List Nat) (d : Endpoint σ) (tr : FrameProof.Flow) :=
  ImplementsPost (Fits encode) (Agrees encode) d tr

def Linked (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat) (d : Endpoint σ) :=
  LinkedPost c p (Fits encode) (Agrees encode) d

theorem link {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : check c p labels tag d.header.size tr = true)
    (model : Implements encode d tr) : Linked c p encode d :=
  linkPost ok mem scan sig code model

end FormalEVM.IR.Auto.FrameProof
