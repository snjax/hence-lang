import Hence.IR.Auto.EventReplay
import Hence.IR.Auto.ReasonPrefix
import Hence.IR.Auto.StaticEffect

/-! A local mutator can validate arguments and execute early checks before
its first static-forbidden operation. Bytecode replay disallows writes in
the prefix, certifies the exact failure bytes at each REVERT, and splits
read-only exceptional execution from ordinary execution at the probe. -/
namespace Hence.IR.Auto.FrameProof
open EVM World.Execution WP
set_option maxHeartbeats 1200000

inductive Deferred where
  | probe (body : GuardPrefix)
  /-- A first SSTORE or LOG already enforces the static exception. -/
  | effect (op : EmitOp) (body : Deferred)
  /-- The remaining ordinary continuation is only legal outside static mode. -/
  | continuation (body : GuardPrefix)
  | step (op : EmitOp) (rest : Deferred)
  | branch (dest : Nat) (no yes : Deferred)
  | reason

namespace Deferred

def check (c : Bytes) (labels : List Nat) (ack : Bool) : Deferred → Nat → Bool
  | .probe body, pc =>
    Region.sees c pc [.op 95,.op 95,.op 93] && body.check c labels false ack (pc+3)
  | .effect op body, pc =>
    op.writes && op.check c labels pc && check c labels ack body (op.after pc)
  | .continuation body, pc => body.check c labels false ack pc
  | .step op rest, pc => !op.writes && op.check c labels pc && check c labels ack rest (op.after pc)
  | .branch d no yes, pc =>
    Region.sees c pc [.op 87] && check c labels ack no (pc+1) &&
    decide (d ∈ labels) && check c labels ack yes d
  | .reason, pc => Region.sees c pc [.op 253]

def eval (ro fault : Bool) (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (s : Storage.State) (Q : LocalPost) (denial : Bytes) :
    Deferred → List Nat → Storage.State → List Nat → Prop
  | .probe body, xs, t, ws =>
    xs.length ≤ 1022 ∧ fault = ro ∧ body.eval data i e time s Q denial xs t ws
  | .effect op body, xs, t, ws =>
    fault = ro ∧ op.eval data i e time (eval false false data i e time s Q denial body) xs t ws
  | .continuation body, xs, t, ws =>
    ro = false ∧ fault = false ∧ body.eval data i e time s Q denial xs t ws
  | .step op rest, xs, t, ws =>
    op.eval data i e time (eval ro fault data i e time s Q denial rest) xs t ws
  | .branch d no yes, k::v::xs, t, ws =>
    if k = d ∧ xs.length ≤ 1024 then
      (v = 0 → eval ro fault data i e time s Q denial no xs t ws) ∧
      (v ≠ 0 → eval ro fault data i e time s Q denial yes xs t ws)
    else False
  | .reason, off::n::_, _, ws =>
    fault = false ∧ off+n ≤ 32*ws.length ∧ EVM.slice (payload ws) off n = denial ∧ Q true s
  | _, _, _, _ => False


theorem sound {tr : Deferred} {ack fault : Bool} {denial : Bytes}
    {j : State} {f : World.Frame} {pc : Nat} {xs ws : List Nat} {t : Storage.State} {Q : LocalPost}
    (free : j.ledger.state.transient f.owner 0 = 0) (ro : fault = true → f.readOnly = true)
    (ok : check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) ack tr pc = true)
    (proof : eval f.readOnly fault (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val (project j f.owner) Q denial tr xs t ws) :
    if fault then Fault j f pc xs t ws else AtMem j f pc xs t ws Q false ack denial := by
  induction tr generalizing pc xs t ws fault with
  | probe body =>
    obtain ⟨gate,valid⟩ := Bool.and_eq_true_iff.mp ok
    have gate' : Gate.Release (j.ledger.code f.codeAt) pc := by
      simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at gate
      exact ⟨gate.1,gate.2.1,gate.2.2⟩
    rw [eval] at proof
    obtain ⟨room,proof⟩ := proof
    obtain ⟨same,proof⟩ := proof
    rw [same]
    cases readOnly : f.readOnly
    case true =>
      rw [ite_eq_left rfl]
      intro gas
      exact Gate.Release.static (p := proc f ⟨pc,xs,payload ws⟩ (patch j f.owner t) gas) gate' room readOnly j
    case false =>
      have fresh := idleSlot (j := patch j f.owner t) (f := f) free
      rw [ite_eq_right (by decide)]
      have tail := GuardPrefix.sound free readOnly valid proof
      simp only [AtMem, inside, Bool.false_eq_true, ite_false, idleSlot free] at tail ⊢
      apply Suffix.straight (cost := 104) tail
      intro gas
      have step := Gate.Release.path_rw
        (p := proc f ⟨pc,xs,payload ws⟩ (patch j f.owner t) gas) gate' room readOnly
      simp only [Gate.release,Gate.write,World.Execution.next,proc,fresh] at step
      exact step
  | effect op body ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨write,first⟩ := Bool.and_eq_true_iff.mp first
    rw [eval] at proof
    obtain ⟨same,proof⟩ := proof
    rw [same]
    cases readOnly : f.readOnly
    · exact EmitOp.sound (op := op) readOnly first proof
        (fun _ _ _ h => by
          apply ih (fault := false) (by simp) last
          rw [readOnly]
          exact h)
    · exact EmitOp.staticFault (op := op) readOnly first proof
        (fun pure => by simp [write] at pure)
  | continuation body =>
    rw [eval] at proof
    obtain ⟨readOnly,rfl,proof⟩ := proof
    exact GuardPrefix.sound free readOnly ok proof
  | step op rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨safe,first⟩ := Bool.and_eq_true_iff.mp first
    cases fault
    · exact EmitOp.soundWhen (op := op) (by intro h; simp [h] at safe) first proof
        (fun _ _ _ h => ih ro last h)
    · exact EmitOp.staticFault (op := op) (ro rfl) first proof (fun _ _ _ _ h => ih ro last h)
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
        have tail := ih ro ok.1.1.2 (proof.1 eq)
        cases fault
        · exact AtMem.pureOp tail path (by decide) room
        · exact Fault.pureOp tail path (by decide) room
      rw [ite_eq_right eq] at path
      have tail := jh ro ok.2 (proof.2 eq)
      cases fault
      · exact AtMem.pureOp tail path (by decide) room
      · exact Fault.pureOp tail path (by decide) room
  | reason =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    obtain ⟨rfl,room,data,post⟩ := proof
    rw [ite_eq_right (by decide)]
    have fits : off+n ≤ (payload ws).length := by rw [payload_size]; exact room
    apply terminal (r := true)
    · change EVM.step (j.ledger.code f.codeAt) _ _ = _
      simp [EVM.step,ok,EVM.paidMemory fits,data]
    · exact ⟨_,(patch_project _ _).symm,post⟩


end Deferred
end Hence.IR.Auto.FrameProof

namespace Hence.IR.Auto.FrameProof.Deferred
open DSL.Fixed EVM World.Execution WidthGuard

structure Trace where
  tests : List Test
  flow : Deferred

def checkHeader (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag : Nat)
    (h : Header) (tr : Trace) :=
  supported h && p.methods.any fun m =>
    let first := Bucket.body m.pc h.size
    let atPC := endPC first tr.tests
    decide (m.tag = tag) && FixedEntry.gate guarded c p m h.size &&
    scan c (GatedBucket.rejectPC p guarded) tr.tests first &&
    tr.flow.check c labels (acknowledges h) atPC

variable {guarded : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header}
    {rows : List FixedEntry.Row} {labels : List Nat} {tr : Trace}
    {pre : InputPre σ} {post : PostFor σ} {d : Endpoint σ}
    {fails : Endpoint σ → σ → Context → List Nat → Bool}
    {why : Endpoint σ → σ → Context → Input → Bytes}

def LinkedFor (c : Bytes) (p : Bucket.Plan) (pre : InputPre σ) (post : PostFor σ)
    (fails : Endpoint σ → σ → Context → List Nat → Bool) (d : Endpoint σ) (ack : Bool) (guarded : Bool := true)
    (why : Endpoint σ → σ → Context → Input → Bytes := fun _ _ _ _ => []) :=
  ∃ ts, Faithful d.header ts ∧
  ∀ (j : State) (f : World.Frame) a, j.ledger.code f.codeAt = c →
    World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    pre f a (project j f.owner) →
    Surface.OnBusy guarded j f ∧
    (¬Gate.locked j f.owner →
      if Region.allowed d.header.size (World.Pure.input f) then
        if accepted d.header (World.Pure.input f) then
          if f.readOnly && fails d a (Surface.message j f) (arguments d.header (WP.words (World.Pure.input f))) then run j f = some ⟨j,.exception,0,[]⟩
          else Receipt j f (post d a (Surface.message j f) (World.Pure.input f) (project j f.owner)) ack
            (why d a (Surface.message j f) (World.Pure.input f))
        else run j f = refused j f (FixedEntry.fee p f d.header guarded + charge (World.Pure.input f) ts)
      else run j f = refused j f (FixedEntry.fee p f d.header guarded))

def ImplementsFor (pre : InputPre σ) (post : PostFor σ)
    (fails : Endpoint σ → σ → Context → List Nat → Bool)
    (why : Endpoint σ → σ → Context → Input → Bytes) (d : Endpoint σ) (tr : Trace) :=
  Faithful d.header tr.tests ∧
  ∀ (j : State) (f : World.Frame) (a : σ) (s : Storage.State), pre f a s →
    accepted d.header (World.Pure.input f) = true →
    tr.flow.eval f.readOnly (f.readOnly && fails d a (Surface.message j f)
      (arguments d.header (WP.words (World.Pure.input f)))) (WP.words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val s
      (post d a (Surface.message j f) (World.Pure.input f) s)
      (why d a (Surface.message j f) (World.Pure.input f)) [] s []

theorem link {tag : Nat} (ok : FixedEntry.Checked c p hs rows guarded)
    (mem : d.header ∈ hs) (dests : jumpdests c = labels) (sig : FixedEntry.tag d.header = tag)
    (code : checkHeader guarded c p labels tag d.header tr = true)
    (model : ImplementsFor pre post fails why d tr) :
    supported d.header = true ∧ LinkedFor c p pre post fails d (acknowledges d.header) guarded why := by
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
      have flow := sound free (fun h => (Bool.and_eq_true_iff.mp h).1) mode (model.2 j f a _ rep clean)
      split at flow
      next fault =>
        rw [ite_eq_left fault]
        simp only [World.Execution.run,native,Bool.false_eq_true,↓reduceIte]
        change World.Execution.eval j (proc f {} j f.gas) = _
        by_cases low : f.gas < FixedEntry.fee p f d.header guarded + charge (World.Pure.input f) tr.tests
        · exact (path f.gas).low low j
        rw [(path f.gas).paid (Nat.le_of_not_gt low)]
        simpa only [patch_project, payload, List.flatMap_nil] using
          flow (f.gas - (FixedEntry.fee p f d.header guarded + charge (World.Pure.input f) tr.tests))
      next ordinary =>
        rw [ite_eq_right ordinary]
        apply complete native
        apply Suffix.straight _ path
        simpa only [AtMem,inside,Bool.false_eq_true,ite_false,idleSlot free,patch_project,
          payload,List.flatMap_nil] using flow
    next dirty => rw [ite_eq_right dirty] at path; exact path
  next bad => exact ok.malformed img native free mem hit bad

end Hence.IR.Auto.FrameProof.Deferred
