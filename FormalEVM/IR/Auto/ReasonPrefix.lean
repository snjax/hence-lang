import FormalEVM.IR.Auto.Narrow
import FormalEVM.IR.Auto.GuardedMemory

/-! Link a guard tree to an unchanged memory-path continuation. A reverting
leaf checks the real slice read by REVERT, including the offset and length.
A plain continuation only certifies the original empty denial payload. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM World.Execution WP
set_option maxHeartbeats 1200000

inductive GuardPrefix where
  | tail (ops : MemoryPath)
  | step (op : EmitOp) (rest : GuardPrefix)
  | branch (dest : Nat) (no yes : GuardPrefix)
  | reason

namespace GuardPrefix

def check (c : Bytes) (labels : List Nat) (held ack : Bool) : GuardPrefix → Nat → Bool
  | .tail ops, pc => MemoryPath.check c labels held ack ops pc
  | .step op rest, pc => op.check c labels pc && check c labels held ack rest (op.after pc)
  | .branch d no yes, pc =>
    Region.sees c pc [.op 87] && check c labels held ack no (pc+1) &&
    decide (d ∈ labels) && check c labels held ack yes d
  | .reason, pc => Region.sees c pc [.op 253]

def eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (s : Storage.State) (Q : LocalPost) (denial : Bytes) :
    GuardPrefix → List Nat → Storage.State → List Nat → Prop
  | .tail ops, xs, t, ws => denial = [] ∧ MemoryPath.eval data i e time s Q ops xs t ws
  | .step op rest, xs, t, ws =>
    op.eval data i e time (eval data i e time s Q denial rest) xs t ws
  | .branch d no yes, k::v::xs, t, ws =>
    if k = d ∧ xs.length ≤ 1024 then
      (v = 0 → eval data i e time s Q denial no xs t ws) ∧
      (v ≠ 0 → eval data i e time s Q denial yes xs t ws)
    else False
  | .reason, off::n::_, _, ws =>
    off+n ≤ 32*ws.length ∧ EVM.slice (payload ws) off n = denial ∧ Q true s
  | _, _, _, _ => False

theorem sound {tr : GuardPrefix} {held ack : Bool} {denial : Bytes}
    {j : State} {f : World.Frame} {pc : Nat} {xs ws : List Nat} {t : Storage.State} {Q : LocalPost}
    (free : j.ledger.state.transient f.owner 0 = 0) (rw : f.readOnly = false)
    (ok : check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) held ack tr pc = true)
    (proof : eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val (project j f.owner) Q denial tr xs t ws) :
    AtMem j f pc xs t ws Q held ack denial := by
  induction tr generalizing pc xs t ws with
  | tail ops =>
    rw [eval] at proof
    obtain ⟨rfl,h⟩ := proof
    exact MemoryPath.sound free rw ok h
  | step op rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    exact EmitOp.sound (op := op) rw first proof (fun _ _ _ h => ih last h)
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check, Region.sees, Bool.and_eq_true, decide_eq_true_eq, and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := World.Pure.input f)
        (s := xs) (x := v) (mem := payload ws) ok.1.1.1 ok.1.2
      by_cases eq : v = 0
      · rw [ite_eq_left eq] at path
        exact (ih ok.1.1.2 (proof.1 eq)).pureOp path (by decide) room
      rw [ite_eq_right eq] at path
      exact (jh ok.2 (proof.2 eq)).pureOp path (by decide) room
  | reason =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    obtain ⟨room,data,post⟩ := proof
    have fits : off+n ≤ (payload ws).length := by rw [payload_size]; exact room
    apply terminal (r := true)
    · change EVM.step (j.ledger.code f.codeAt) _ _ = _
      simp [EVM.step,ok,EVM.paidMemory fits,data]
    · exact ⟨_,(patch_project _ _).symm,post⟩

end GuardPrefix
end FormalEVM.IR.Auto.FrameProof

namespace FormalEVM.IR.Auto.FrameProof.GuardPrefix
open DSL.Fixed EVM World.Execution WidthGuard

structure Trace where
  tests : List Test
  flow : GuardPrefix

def guardedFlow (tr : GuardPrefix) (c : Bytes) (labels : List Nat) (ack : Bool) (pc : Nat) :=
  (guards c pc && check c labels true ack tr (pc+4)) ||
  (Region.sees c pc [.op 95,.op 95,.op 93] && check c labels false ack tr (pc+3))

def checkHeader (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag : Nat)
    (h : Header) (tr : Trace) :=
  supported h && p.methods.any fun m =>
    let first := Bucket.body m.pc h.size
    let atPC := endPC first tr.tests
    decide (m.tag = tag) && FixedEntry.gate guarded c p m h.size &&
    scan c (GatedBucket.rejectPC p guarded) tr.tests first &&
    tr.flow.guardedFlow c labels (acknowledges h) atPC

variable {guarded : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header}
    {rows : List FixedEntry.Row} {labels : List Nat} {tr : Trace}
    {pre : InputPre σ} {post : PostFor σ} {d : Endpoint σ}
    {why : Endpoint σ → σ → Context → Input → Bytes}

def ImplementsFor (pre : InputPre σ) (post : PostFor σ)
    (why : Endpoint σ → σ → Context → Input → Bytes) (d : Endpoint σ) (tr : Trace) :=
  Faithful d.header tr.tests ∧
  ∀ (j : State) (f : World.Frame) (a : σ) (s : Storage.State), pre f a s →
    accepted d.header (World.Pure.input f) = true →
    tr.flow.eval (WP.words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val s
      (post d a (Surface.message j f) (World.Pure.input f) s)
      (why d a (Surface.message j f) (World.Pure.input f)) [] s []

theorem link {tag : Nat} (ok : FixedEntry.Checked c p hs rows guarded)
    (mem : d.header ∈ hs) (dests : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : checkHeader guarded c p labels tag d.header tr = true)
    (model : ImplementsFor pre post why d tr) :
    supported d.header = true ∧ LinkedFor c p pre post d (acknowledges d.header) guarded why := by
  simp only [checkHeader,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨header,m,member,⟨⟨eq,gate⟩,widths⟩,mode⟩ := code
  refine ⟨header,tr.tests,model.1,?_⟩
  intro j f a img native hit rep
  refine ⟨Surface.onBusy ok img native,?_⟩
  intro unlocked
  have free : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction unlocked
  split
  next allow =>
    have path := route ok img native free member gate (hit.trans (sig.trans eq.symm)) allow widths model.1
    dsimp only at path
    split
    next clean =>
      rw [ite_eq_left clean] at path
      rw [← dests,← img] at mode
      simp only [guardedFlow,Bool.or_eq_true,Bool.and_eq_true] at mode
      rcases mode with ⟨lock,valid⟩ | ⟨probe,valid⟩
      · have acq := acquireOf lock
        cases ro : f.readOnly
        · exact path.acquire acq native ro (sound free ro valid (model.2 j f a _ rep clean))
        · exact path.violation acq native ro
      · have zero : Gate.Release (j.ledger.code f.codeAt) (endPC (Bucket.body m.pc d.header.size) tr.tests) := by
          simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at probe
          exact ⟨probe.1,probe.2.1,probe.2.2⟩
        cases ro : f.readOnly
        · exact path.probe zero native ro free (sound free ro valid (model.2 j f a _ rep clean))
        · exact path.staticProbe zero native ro
    next dirty => rw [ite_eq_right dirty] at path; exact path
  next bad => exact ok.malformed img native free mem hit bad

end FormalEVM.IR.Auto.FrameProof.GuardPrefix
