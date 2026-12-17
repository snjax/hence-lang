import FormalEVM.IR.Auto.Batch.FlowEstimates
import FormalEVM.IR.Auto.Batch.PairWrites

/-! A typed denial and a successful spend share the checked prefix. Price the
larger continuation at each JUMPI, tracking memory growth along each branch.
At REVERT the slice is already paid for, as required by GuardPrefix.eval. -/
namespace FormalEVM.IR.Auto.FrameProof.GuardPrefix
open EVM World World.Execution WP Remote
set_option maxHeartbeats 1800000

def limit : Nat → GuardPrefix → Nat
  | n, .tail ops => MemoryPath.limit n ops
  | n, .step op rest => emitLimit n op + limit (emitWords n op) rest
  | n, .branch _ no yes => 10 + max (limit n no) (limit n yes)
  | _, .reason => 0

theorem within {tr : GuardPrefix} {held ack : Bool} {denial : EVM.Bytes}
    {j : State} {f : World.Frame} {pc : Nat} {xs ws : List Nat} {t : Storage.State} {Q : LocalPost}
    (ready : Ready j f true)
    (ok : check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) held ack tr pc = true)
    (proof : eval (words (Pure.input f)) (Pure.input f) (context j f)
      j.ledger.state.timestamp.val (project j f.owner) Q denial tr xs t ws) :
    Within (locked := held) j f true j (Terminal j ack) (limit ws.length tr) pc xs ws t := by
  induction tr generalizing pc xs t ws with
  | tail ops =>
    rw [eval] at proof
    exact MemoryPath.within ready ok proof.2
  | step op rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [limit]
    refine Within.emitScoped (op:=op) (tail:=eval _ _ _ _ _ Q denial rest)
      ready (by cases op <;> trivial) first proof ?_
    intro ys u zs h eq
    rw [← eq]
    exact ih last h
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    rw [limit]
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := Pure.input f)
        (s := xs) (x := v) (mem := payload ws) ok.1.1.1 ok.1.2
      by_cases eq : v = 0
      · rw [ite_eq_left eq] at path
        exact ((ih ok.1.1.2 (proof.1 eq)).pureOp path (by decide) room).weaken (by omega)
      rw [ite_eq_right eq] at path
      exact ((jh ok.2 (proof.2 eq)).pureOp path (by decide) room).weaken (by omega)
  | reason =>
    rcases xs with _|⟨off,_|⟨n,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    obtain ⟨room,data,_⟩ := proof
    have fits : off+n ≤ (payload ws).length := by rw [payload_size]; exact room
    apply Within.stop
    intro p pt _ gas _
    have point := pt.fund gas
    have h : EVM.step (image (Remote.fund p gas)) (Pure.input (Remote.fund p gas).env)
        (Remote.fund p gas).cpu = .halt 0 true denial := by
      rw [point.code,point.cpu]
      simp only [EVM.step,ok,paidMemory fits,data]
    unfold payment
    rw [halt (halt_pure h (Nat.zero_le _)) j]
    simp [World.Execution.close]

end FormalEVM.IR.Auto.FrameProof.GuardPrefix

namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def priceGuard (p : Bucket.Plan) (h : Header) (t : GuardPrefix.Trace) : Option MoveEstimate :=
  if h.view = false then
    let body := t.flow.limit 0 + exitCap (WidthGuard.acknowledges h) + WidthGuard.cap t.tests
    some ⟨h.canonical,body,frameEstimate p h body⟩
  else none

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ds : List (Endpoint σ)}

/-- Preserve the denial payload of the semantic certificate, even though
the numeric cap is independent of which denial is reached. -/
def GuardFunded (c : Bytes) (p : Bucket.Plan) (pre : WidthGuard.InputPre σ)
    (post : PostFor σ) (why : Endpoint σ → σ → Context → Input → Bytes)
    (d : Endpoint σ) (tr : GuardPrefix.Trace) :=
  ∀ {j : State} {f : World.Frame} {a : σ} {b : MoveEstimate},
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = FixedEntry.tag d.header →
    Region.allowed d.header.size (World.Pure.input f) →
    WidthGuard.accepted d.header (World.Pure.input f) = true →
    Remote.Ready j f true → pre f a (project j f.owner) →
    priceGuard p d.header tr = some b →
    BoundedReceipt j f (post d a (Surface.message j f) (World.Pure.input f) (project j f.owner))
      b.frame (WidthGuard.acknowledges d.header) (why d a (Surface.message j f) (World.Pure.input f))

theorem guardFunded {d : Endpoint σ} {t : GuardPrefix.Trace} {tag : Nat}
    {hs : List Header} {req : WidthGuard.InputPre σ} {post : PostFor σ}
    {why : Endpoint σ → σ → Context → Input → Bytes}
    (h : FixedEntry.Checked c p hs rows) (scan : jumpdests c = labels)
    (id : FixedEntry.tag d.header = tag)
    (checked : GuardPrefix.checkHeader true c p labels tag d.header t = true)
    (imp : GuardPrefix.ImplementsFor req post why d t) :
    GuardFunded c p req post why d t := by
  intro j f a b img native hit allow clean ready rep price
  unfold priceGuard at price
  split at price <;> try contradiction
  rename_i write
  obtain rfl := Option.some.inj price
  simp only [GuardPrefix.checkHeader,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨_,m,member,⟨⟨eq,gate⟩,widths⟩,mode⟩ := checked
  have path := WidthGuard.route h img native ready.free member gate
    (hit.trans (id.trans eq.symm)) allow widths imp.1
  dsimp only at path
  rw [ite_eq_left clean] at path
  subst labels c
  have model := imp.2 j f a _ rep clean
  have rw := ready.writable rfl
  have fee := WidthGuard.charge_le (World.Pure.input f) t.tests
  simp only [GuardPrefix.guardedFlow,Bool.or_eq_true,Bool.and_eq_true] at mode
  rcases mode with ⟨lock,ok⟩ | ⟨probe,ok⟩
  · have acq := acquireOf lock
    refine path.boundTail native
      (path.acquire acq native rw (GuardPrefix.sound ready.free rw ok model))
      ?_ (Remote.acquireBill acq rw) (GuardPrefix.within ready ok model) ?_
    · exact ⟨rfl,rfl,(congrArg (·.ledger)
        (patch_project (writeTransient j f.owner 0 1) f.owner)).symm,rfl,rfl⟩
    · simp only [frameEstimate_eq hit allow,write,Bool.false_eq_true,↓reduceIte,List.length_nil]
      omega
  · have zero : Gate.Release (j.ledger.code f.codeAt)
        (WidthGuard.endPC (Bucket.body m.pc d.header.size) t.tests) := by
      simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at probe
      exact ⟨probe.1,probe.2.1,probe.2.2⟩
    refine path.boundTail native
      (path.probe zero native rw ready.free (GuardPrefix.sound ready.free rw ok model))
      ?_ (probeBill zero rw) (GuardPrefix.within ready ok model) ?_
    · refine ⟨rfl,rfl,?_,rfl,rfl⟩
      change (writeTransient j f.owner 0 0).ledger = (patch j f.owner (project j f.owner)).ledger
      rw [idleSlot ready.free,patch_project]
    · simp only [frameEstimate_eq hit allow,write,Bool.false_eq_true,↓reduceIte,List.length_nil]
      omega

def PairFunded (c : Bytes) (p : Bucket.Plan) (events : List Event)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (d : Endpoint σ) : PairWrites.Trace → Prop
  | .inl t => LocalFundedFor c p (PairWrites.premise slots pairs d)
      (PairWrites.after events slots pairs) d t.flow t.tests (WidthGuard.acknowledges d.header)
  | .inr t => GuardFunded c p (PairWrites.premise slots pairs d)
      (PairWrites.typedAfter events slots pairs) PairWrites.why d t

theorem pairWriteSchedule {ts : List PairWrites.Trace} (events : List Event)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyHeaders (PairWrites.checkTrace true) c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (PairWrites.ImplementsTrace events slots pairs) (pick ds indices) ts) :
    obligations (PairFunded c p events slots pairs) (pick ds indices) ts := by
  apply certifyRows (PairWrites.checkTrace true) ok scan wire bytes proofs
  intro d tag t h _ dests id checked imp
  cases t with
  | inl t =>
    exact widthFunded (req:=PairWrites.premise slots pairs d)
      (post:=PairWrites.after events slots pairs) (t:=t) (ack:=WidthGuard.acknowledges d.header)
      h dests id (Bool.and_eq_true_iff.mp checked).2 imp
  | inr t =>
    exact guardFunded (req:=PairWrites.premise slots pairs d)
      (post:=PairWrites.typedAfter events slots pairs) (why:=PairWrites.why) (t:=t)
      h dests id checked imp

/-- Keep logical storage in the erased proof. Pricing only traverses traces,
never the address-indexed storage representation. -/
def pairWriteEstimates {ts : List PairWrites.Trace} {meaning : Endpoint σ → PairWrites.Trace → Prop}
    (c : Bytes) (p : Bucket.Plan) (proof : obligations meaning ds ts) :=
  estimateRows (meaning := meaning) (ds := ds) (ts := ts)
    (fun h tr => some (match tr with
      | .inl t => priceWidths c p h t.flow t.tests (WidthGuard.acknowledges h)
      | .inr t => priceGuard p h t)) proof

end FormalEVM.IR.Auto.Batch.Timed.Calls
