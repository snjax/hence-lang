import FormalEVM.IR.Auto.Events
import FormalEVM.IR.Auto.Remote.Sequence.Log
import FormalEVM.Proof.MemOps
import FormalEVM.World.GatedStorage

/-! A relocatable LOG block. The caller places event fields in declaration
    order above an arbitrary stack suffix. Data fields are pulled past the
    pending topics and written into existing scratch space, starting at zero.
    No constraint is placed on the previous contents of scratch. -/
namespace FormalEVM.IR.Auto.ServiceEmit
open EVM Region FrameProof.Remote
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

structure Block where
  ok : Bool
  stop : Nat
  fee : Nat

def rotate (c : Bytes) (pc : Nat) : Nat → Bool
  | 0 => true
  | 1 => sees c pc [.op 0x90]
  | 2 => sees c pc [.op 0x90,.op 0x91]
  | 3 => sees c pc [.op 0x90,.op 0x91,.op 0x92]
  | _ => false

def pushFee (n : Nat) := if n = 0 then 2 else 3

def scan (c : Bytes) (tag : Nat) : List Bool → Nat → Nat → Nat → Block
  | [], t, n, pc =>
    ⟨decide (t ≤ 3) && sees c pc [.lit 32 tag,.lit (width n) n,.op 0x5f,.op (160+(t+1))],
     pc+33+1+width n+2, 3 + (pushFee n + (2 + (375 + 375*(t+1) + 8*n)))⟩
  | true::bs, t, n, pc => scan c tag bs (t+1) n pc
  | false::bs, t, n, pc =>
    let next := scan c tag bs t (n+32) (pc+t+1+width n+1)
    ⟨rotate c pc t && sees c (pc+t) [.lit (width n) n,.op 0x52] && next.ok,
     next.stop, 3*t + (pushFee n + (3 + next.fee))⟩

def block (c : Bytes) (pc : Nat) (ev : DSL.Event) :=
  scan c (eventTag ev) ev.indexed 0 0 pc

def scratch (ev : DSL.Event) := 32 * ev.indexed.count false

variable {c : Bytes} {i : Input} {e : Storage.Env} {s : Storage.State}
  {pc tag : Nat} {xs : List Nat} {m : Bytes}

private theorem pull (ts : List Nat) (v : Nat) (ok : rotate c pc ts.length = true)
    (room : ts.length + 1 + xs.length ≤ 1024) :
    Path c i ⟨pc,ts ++ v::xs,m⟩ (3*ts.length) ⟨pc+ts.length,v::(ts ++ xs),m⟩ := by
  rcases ts with _|⟨a,_|⟨b,_|⟨d,_|⟨h,ts⟩⟩⟩⟩
  · exact .refl _
  · simp only [List.length_cons,List.length_nil,rotate,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .first (g:=3) (by simp only [step,ok.1]; rfl) (by simp at room ⊢; omega) (.refl _)
  · simp only [List.length_cons,List.length_nil,rotate,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine .first (g:=3) (b:=⟨pc+1,b::a::v::xs,m⟩) (by simp only [step,ok.1]; rfl) (by simp at room ⊢; omega) ?_
    exact .first (g:=3) (by simp only [step,ok.2.1]; rfl) (by simp at room ⊢; omega) (.refl _)
  · simp only [List.length_cons,List.length_nil,rotate,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine .first (g:=3) (b:=⟨pc+1,b::a::d::v::xs,m⟩) (by simp only [step,ok.1]; rfl) (by simp at room ⊢; omega) ?_
    refine .first (g:=3) (b:=⟨pc+2,d::a::b::v::xs,m⟩) (by simp only [step,ok.2.1]; rfl) (by simp at room ⊢; omega) ?_
    exact .first (g:=3) (by simp only [step,ok.2.2.1]; rfl) (by simp at room ⊢; omega) (.refl _)
  · simp [rotate] at ok

private theorem immediate {v : Nat} (op : (c[pc]?.getD 0).toNat = 95+width v)
    (arg : read (width v) (c.drop (pc+1)) = v) :
    step c i ⟨pc,xs,m⟩ = .next (pushFee v) ⟨pc+1+width v,v::xs,m⟩ := by
  unfold pushFee
  unfold width at *
  by_cases z : v = 0
  · subst v
    simp only [ite_true] at op ⊢
    simp only [step,op]
  simp only [z,ite_false] at op arg ⊢
  by_cases lt : v < 256 <;> simp only [lt,ite_true,ite_false] at arg op ⊢ <;>
    simp only [step,op] <;> rw [← arg] <;> rfl

private theorem flush (ts : List Nat) (front tail : Bytes)
    (ok : (scan c tag [] ts.length front.length pc).ok = true)
    (room : ts.length + xs.length ≤ 1021) (rw : e.static = false) :
    Storage.Plain c i e ⟨pc,ts ++ xs,front ++ tail⟩ s
      (scan c tag [] ts.length front.length pc).fee
      ⟨(scan c tag [] ts.length front.length pc).stop,xs,front ++ tail⟩
      {s with logs := s.logs ++ [⟨e.self,tag::ts,front⟩]} := by
  simp only [scan,sees,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  obtain ⟨count,⟨push,data⟩,⟨size,n⟩,zero,log,_⟩ := ok
  refine Storage.join (Storage.one (g:=3) (t:=s) (b:=⟨pc+33,tag::(ts++xs),front++tail⟩)
    (Storage.step_next ?_) (by simp; omega)) ?_
  · simp only [step,push]
    rw [←data]
    rfl
  refine Storage.join (Storage.one (Storage.step_next (immediate size n))
    (by simp [pushFee]; split <;> omega)) ?_
  refine Storage.join (Storage.one (t:=s) (g:=2)
    (b:=⟨pc+33+1+width front.length+1,0::front.length::tag::(ts++xs),front++tail⟩)
    (Storage.step_next (by simp only [step,zero])) (by simp; omega)) ?_
  refine Storage.one ?_ (by simp; omega)
  have h := Journal.step (i:=i) (t:=s) (mem:=front++tail) (off:=0) (n:=front.length)
    (xs:=(tag::ts) ++ xs) log (by omega) (by simp) rw
  have fit : 0 + front.length ≤ (front ++ tail).length := by simp
  simp only [Journal.price,Journal.record,paidMemory fit,Nat.add_zero,sliceTaken fit,
    List.drop_zero,List.take_left,Storage.extend,ite_eq_left (Or.inr fit)] at h
  rw [show ts.length+1 = (tag::ts).length by rfl,List.take_left,List.drop_left] at h
  exact h

private def selected (b : Bool) (flags : List Bool) (args : List Nat) :=
  (flags.zip args).filterMap fun (isTopic, v) => if isTopic == b then some v else none

private def payload (flags : List Bool) (args : List Nat) :=
  (selected false flags args).flatMap (write 32)

private def fill (m front : Bytes) := front ++ m.drop front.length

private theorem sound (flags : List Bool) (args ts : List Nat) (front : Bytes)
    (ok : (scan c tag flags ts.length front.length pc).ok = true)
    (arity : args.length = flags.length)
    (room : ts.length + args.length + xs.length ≤ 1021)
    (fits : front.length + 32 * flags.count false ≤ m.length) (rw : e.static = false) :
    Storage.Plain c i e ⟨pc,ts ++ (args ++ xs),fill m front⟩ s
      (scan c tag flags ts.length front.length pc).fee
      ⟨(scan c tag flags ts.length front.length pc).stop,xs,fill m (front ++ payload flags args)⟩
      {s with logs := s.logs ++ [⟨e.self,tag::(ts ++ selected true flags args),front ++ payload flags args⟩]} := by
  induction flags generalizing args ts front pc with
  | nil =>
    simp at arity
    subst args
    simpa [selected,payload,fill] using
      flush (i:=i) (s:=s) (xs:=xs) ts front (m.drop front.length) ok (by simp at room; omega) rw
  | cons b bs ih =>
    cases args with
    | nil => simp at arity
    | cons a as =>
      simp only [List.length_cons,Nat.succ.injEq] at arity room
      cases b
      · simp only [scan,Bool.and_eq_true] at ok ⊢
        obtain ⟨⟨rot,body⟩,rest⟩ := ok
        simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at body
        obtain ⟨⟨push,k⟩,store,_⟩ := body
        simp at fits
        have enough : front.length + 32 ≤ m.length := by omega
        have size : front.length + 32 ≤ (fill m front).length := by simp [fill]; omega
        have bytes : put (fill m front) front.length (write 32 a) =
            fill m (front ++ write 32 a) := by
          unfold fill
          rw [putPrefix rfl enough,List.length_append,write_length]
        refine Storage.join (Storage.Path.ofPure
          (pull (xs:=as++xs) ts a rot (by simp;omega))) ?_
        refine Storage.join (Storage.one (Storage.step_next (immediate push k))
          (by simp [pushFee]; split <;> omega)) ?_
        refine Storage.join (Storage.one (Storage.step_next (storePaid store size bytes))
          (by simp;omega)) ?_
        have more := ih as ts (front ++ write 32 a) (by simpa using rest)
          arity (by omega) (by simp;omega)
        simpa [selected,payload,List.append_assoc] using more
      · simp at fits
        have more := ih as (ts ++ [a]) front (pc:=pc) (by simpa [scan] using ok) arity
          (by simp;omega) fits
        simpa [scan,selected,payload,List.append_assoc] using more

theorem checked {ev : DSL.Event} {args : List Nat}
    (ok : (block c pc ev).ok = true) (arity : args.length = ev.indexed.length)
    (room : args.length + xs.length ≤ 1021) (fits : scratch ev ≤ m.length)
    (rw : e.static = false) :
    ∃ buf, buf.length = m.length ∧ Storage.Plain c i e ⟨pc,args ++ xs,m⟩ s
      (block c pc ev).fee ⟨(block c pc ev).stop,xs,buf⟩
      (logOne s e ⟨ev,args⟩) := by
  have h := sound (s:=s) (i:=i) (m:=m) ev.indexed args [] [] ok arity
    (xs:=xs) (by simpa using room) (by simpa [scratch] using fits) rw
  have len : (payload ev.indexed args).length = scratch ev := by
    unfold scratch
    suffices ∀ (bs : List Bool) (as : List Nat), as.length = bs.length →
        (payload bs as).length = 32 * bs.count false from this _ _ arity
    intro bs
    induction bs with
    | nil => simp [payload,selected]
    | cons b bs ih =>
      rintro (_ | ⟨v,as⟩) eq
      · simp at eq
      have q := ih as (by simpa using eq)
      unfold payload selected at q
      cases b <;> simp [payload,selected] at q ⊢ <;> omega
  refine ⟨fill m (payload ev.indexed args), by simp [fill,len]; omega, ?_⟩
  simpa only [List.nil_append,fill,List.length_nil,List.drop_zero] using! h

open World.Execution
open World hiding Bytes

def recorded (p : Process) (item : Occurrence) :=
  let j := p.journal
  let l := j.ledger.state
  {j with ledger := {j.ledger with state :=
    {l with logs := l.logs ++ [encodeLog p.env.owner item]}}}

theorem linear {code : Bytes} {pc : Nat} {p : Process} {m : Bytes}
    {ev : DSL.Event} {args xs : List Nat} (ok : (block code pc ev).ok = true)
    (arity : args.length = ev.indexed.length) (room : args.length + xs.length ≤ 1021)
    (fits : scratch ev ≤ m.length) (rw : p.env.readOnly = false)
    (img : image p = code) (cpu : p.cpu = ⟨pc,args ++ xs,m⟩) :
    ∃ buf : Bytes, buf.length = m.length ∧ Gate.Linear p (block code pc ev).fee
      (next p (block code pc ev).fee ⟨(block code pc ev).stop,xs,buf⟩ (recorded p ⟨ev,args⟩)) := by
  obtain ⟨buf,len,h⟩ := checked (s:=project p.journal p.env.owner) (i:=Pure.input p.env)
      (e:=Execution.context p.journal p.env) ok arity room fits rw
  refine ⟨buf,len,?_⟩
  rw [←patch_project (recorded p ⟨ev,args⟩) p.env.owner]
  apply Gate.Linear.storage
  rw [img,cpu]
  exact h

/-- Emit an already staged event. The topics are on the stack, while the
    unindexed fields occupy the prefix of scratch. The data beyond that prefix
    and the rest of the stack are unchanged. -/
theorem prepared {code : Bytes} {pc : Nat} {p : Process} {item : Occurrence}
    {ts xs : List Nat} {front tail : Bytes}
    (ok : (scan code (eventTag item.event) [] ts.length front.length pc).ok = true)
    (topics : fields true item = ts) (bytes : (fields false item).flatMap (write 32) = front)
    (room : ts.length + xs.length ≤ 1021) (rw : p.env.readOnly = false)
    (img : image p = code) (cpu : p.cpu = ⟨pc,ts ++ xs,front ++ tail⟩) :
    let log := scan code (eventTag item.event) [] ts.length front.length pc
    Gate.Linear p log.fee (next p log.fee ⟨log.stop,xs,front ++ tail⟩ (recorded p item)) := by
  have h := flush (xs:=xs) (s:=project p.journal p.env.owner) (i:=Pure.input p.env)
    (e:=Execution.context p.journal p.env) ts front tail ok room rw
  dsimp only
  rw [←patch_project (recorded p item) p.env.owner]
  apply Gate.Linear.storage
  rw [img,cpu]
  change Storage.Plain code _ _ _ _ _ _
    (logOne (project p.journal p.env.owner) (Execution.context p.journal p.env) item)
  simp only [logOne,encodeLog,topics,bytes]
  exact h

end FormalEVM.IR.Auto.ServiceEmit
