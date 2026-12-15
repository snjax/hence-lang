import FormalEVM.IR.Auto.WidthGuard

namespace FormalEVM.IR.Auto.FrameProof.WidthGuard
open EVM DSL.Fixed World.Execution

structure Trace where
  tests : List Test
  flow : FrameProof.Flow

def checkAs (ack : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (tr : Trace) :=
  p.methods.any fun m =>
    let first := Bucket.body m.pc size
    let atPC := endPC first tr.tests
    decide (m.tag = tag) && Bucket.gate c m.pc size (GatedBucket.rejectPC p) &&
    scan c (GatedBucket.rejectPC p) tr.tests first &&
    ((guards c atPC && tr.flow.check c labels true ack (atPC+4)) ||
     (Region.sees c atPC [.op 95,.op 95,.op 93] && tr.flow.check c labels false ack (atPC+3)))

abbrev check := checkAs false

def acknowledges (h : Header) : Bool := decide (h.outputs = [.scalar .bool])

def supported (h : Header) : Bool := h.outputs.isEmpty || acknowledges h

def checkHeader (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag : Nat)
    (h : Header) (tr : Trace) :=
  supported h && checkAs (acknowledges h) c p labels tag h.size tr

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header}
    {rows : List FixedEntry.Row} {labels : List Nat} {tr : Trace}
    {pre : σ → Storage.State → Prop} {post : PostFor σ} {d : Endpoint σ}

abbrev InputPre (σ : Type) := World.Frame → σ → Storage.State → Prop

def ImplementsFor (pre : InputPre σ) (post : PostFor σ)
    (d : Endpoint σ) (tr : Trace) :=
  Faithful d.header tr.tests ∧
  ∀ (j : State) (f : World.Frame) (a : σ) (s : Storage.State), pre f a s →
    accepted d.header (World.Pure.input f) = true →
    tr.flow.eval (WP.words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val s
      (post d a (Surface.message j f) (World.Pure.input f) s) [] s

abbrev Implements (pre : σ → Storage.State → Prop) := ImplementsFor (fun _ => pre)

def LinkedFor (c : Bytes) (p : Bucket.Plan) (pre : InputPre σ) (post : PostFor σ)
    (d : Endpoint σ) (ack : Bool) :=
  ∃ ts, Faithful d.header ts ∧
  ∀ (j : State) (f : World.Frame) a, j.ledger.code f.codeAt = c →
    World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    pre f a (project j f.owner) →
    (Gate.locked j f.owner → run j f = some (Gate.refusal j f.gas)) ∧
    (¬Gate.locked j f.owner →
      if Region.allowed d.header.size (World.Pure.input f) then
        if accepted d.header (World.Pure.input f) then
          if f.readOnly then run j f = some ⟨j,.exception,0,[]⟩
          else Receipt j f (post d a (Surface.message j f) (World.Pure.input f) (project j f.owner)) ack
        else run j f = refused j f (FixedEntry.fee p f d.header + charge (World.Pure.input f) ts)
      else run j f = refused j f (FixedEntry.fee p f d.header))

abbrev LinkedAs (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop) :=
  LinkedFor c p (fun _ => pre)

theorem linkFor {requirement : InputPre σ} {ack : Bool} {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (dests : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : checkAs ack c p labels tag d.header.size tr = true)
    (model : ImplementsFor requirement post d tr) : LinkedFor c p requirement post d ack := by
  simp only [checkAs,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at code
  obtain ⟨m,member,⟨⟨eq,gate⟩,widths⟩,mode⟩ := code
  refine ⟨tr.tests,model.1,?_⟩
  intro j f a img native hit rep
  have installed := GatedBucket.installed ok.router
  constructor
  · intro busy
    exact (show Gate.Installed (j.ledger.code f.codeAt) _ from img.symm ▸ installed).run_locked native busy
  intro unlocked
  have free : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction unlocked
  split
  next allow =>
    have path := route ok img native free member gate (hit.trans (sig.trans eq.symm)) allow widths model.1
    dsimp only at path
    split
    next clean =>
      rw [ite_eq_left clean] at path
      rcases mode with ⟨lock,valid⟩ | ⟨probe,valid⟩
      · have acq := acquireOf lock
        rw [← img] at acq
        cases ro : f.readOnly
        · exact path.acquire acq native ro (Flow.sound img dests free ro valid (model.2 j f a _ rep clean))
        · exact path.violation acq native ro
      · have zero : Gate.Release c (endPC (Bucket.body m.pc d.header.size) tr.tests) := by
          simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at probe
          exact ⟨probe.1,probe.2.1,probe.2.2⟩
        rw [← img] at zero
        cases ro : f.readOnly
        · exact path.probe zero native ro free (Flow.sound img dests free ro valid (model.2 j f a _ rep clean))
        · exact path.staticProbe zero native ro
    next dirty => rw [ite_eq_right dirty] at path; exact path
  next bad => exact ok.malformed img native free mem hit bad

/-- Preserve the original arity for the group collector and old certificates. -/
abbrev Linked (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop)
    (post : PostFor σ) (d : Endpoint σ) := LinkedAs c p pre post d false

theorem link {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (dests : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : check c p labels tag d.header.size tr = true)
    (model : Implements pre post d tr) : Linked c p pre post d :=
  linkFor (ack := false) ok mem dests sig code model

def LinkedHeaderFor (c : Bytes) (p : Bucket.Plan) (pre : InputPre σ)
    (post : PostFor σ) (d : Endpoint σ) :=
  supported d.header = true ∧ LinkedFor c p pre post d (acknowledges d.header)

abbrev LinkedHeader (c : Bytes) (p : Bucket.Plan) (pre : σ → Storage.State → Prop) :=
  LinkedHeaderFor c p (fun _ => pre)

theorem linkHeaderFor {requirement : InputPre σ} {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (dests : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : checkHeader c p labels tag d.header tr = true)
    (model : ImplementsFor requirement post d tr) : LinkedHeaderFor c p requirement post d := by
  obtain ⟨okHeader,path⟩ := Bool.and_eq_true_iff.mp code
  exact ⟨okHeader,linkFor ok mem dests sig path model⟩

theorem linkAs {ack : Bool} {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (dests : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : checkAs ack c p labels tag d.header.size tr = true)
    (model : Implements pre post d tr) : LinkedAs c p pre post d ack :=
  linkFor ok mem dests sig code model

theorem linkHeader {tag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (dests : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : checkHeader c p labels tag d.header tr = true)
    (model : Implements pre post d tr) : LinkedHeader c p pre post d :=
  linkHeaderFor ok mem dests sig code model

theorem uint (data : Bytes) : EVM.read 32 data < 2^256 := read_lt 32 data

end FormalEVM.IR.Auto.FrameProof.WidthGuard
