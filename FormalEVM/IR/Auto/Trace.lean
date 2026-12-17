import FormalEVM.IR.Auto.WP
import FormalEVM.IR.Checked.Plain

/-! A fast path for straight lines. Check concrete bytes once, then evaluate
symbolic stacks independently of code size. The accelerated instruction rules
are justified against the ordinary weakest precondition. -/
namespace FormalEVM.IR.Auto.WP
open EVM
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

inductive Op where
  | push (width value : Nat)
  | label | zero | input | size | value | caller | load | pop | iszero
  | shr | dupTop
  | binary (op : Checked.Plain)
  deriving Repr

def Op.insn : Op → Region.Insn
  | .push w x => .lit w x
  | .label => .op 0x5b
  | .zero => .op 0x5f
  | .input => .op 0x35
  | .size => .op 0x36
  | .value => .op 0x34
  | .caller => .op 0x33
  | .load => .op 0x54
  | .pop => .op 0x50
  | .iszero => .op 0x15
  | .shr => .op 0x1c
  | .dupTop => .op 0x80
  | .binary op => .op op.code

def Op.bytes : Op → Nat
  | .push w _ => 1+w
  | _ => 1

/-- Abstract word feed for partial evaluation. The soundness theorem supplies
the EVM decoder. Reduction of the symbolic stack never inspects calldata. -/
def words (i : Input) (off : Nat) := read 32 (i.data.drop off)

def Op.exec (data : Nat → Nat) (i : Input) (e : Storage.Env) : Op → List Nat → Storage.State →
    Option (List Nat × Storage.State)
  | .push w x, xs, t => if 1 ≤ w ∧ w ≤ 32 then some (x::xs,t) else none
  | .label, xs, t => some (xs,t)
  | .zero, xs, t => some (0::xs,t)
  | .input, off::xs, t => some (data off::xs,t)
  | .size, xs, t => some (i.data.length::xs,t)
  | .value, xs, t => some (i.value::xs,t)
  | .caller, xs, t => some (e.caller::xs,t)
  | .load, k::xs, t => some (t.current k::xs,t.touch k)
  | .pop, _::xs, t => some (xs,t)
  | .iszero, x::xs, t => some (flag (x = 0)::xs,t)
  | .dupTop, x::xs, t => some (x::x::xs,t)
  | .shr, k::x::xs, t => some ((x >>> k)::xs,t)
  | .binary op, x::y::xs, t => some (op.word x y::xs,t)
  | _, _, _ => none

variable {c : Bytes} {i : Input} {e : Storage.Env} {o : Frame} {pc : Nat}
  {s t u : Storage.State} {Q : Post} {K : Goal} {xs ys : List Nat}

/-- Local step prices. Storage reads include the cold access case. -/
def Op.maxGas : Op → Nat
  | .binary b => b.fee
  | .load => 2100
  | .label => 1
  | .caller | .size | .value | .zero | .pop => 2
  | _ => 3

theorem Op.simulateCap (m : Bytes) {op : Op} (ok : Region.sees c pc [op.insn] = true)
    (run : op.exec (words i) i e xs t = some (ys,u)) :
    ∃ cost, 0 < cost ∧ cost ≤ op.maxGas ∧ Storage.step c i e ⟨pc,xs,m⟩ t =
      .next cost 0 ⟨pc+op.bytes,ys,m⟩ u := by
  cases op <;> simp only [insn,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
  case push w x =>
    simp only [exec] at run
    split at run <;> try contradiction
    next hw =>
      cases run
      rw [bytes,← Nat.add_assoc]
      exact ⟨3,by decide,Nat.le_refl _,Storage.step_next (Checked.pushWide hw ok.1 ok.2)⟩
  case dupTop =>
    cases xs <;> try contradiction
    cases run
    exact ⟨3, by decide, by decide, Storage.step_next (by simp only [step,ok]; rfl)⟩
  case shr =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    cases run
    exact ⟨3, by decide, by decide, Storage.step_next (by simp only [step,ok]; rfl)⟩
  case binary b =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [exec,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨b.fee,by cases b <;> decide,Nat.le_refl _,Storage.step_next (b.step x y ok)⟩
  case load =>
    cases xs with
    | nil => contradiction
    | cons k xs =>
      simp only [exec,Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      refine ⟨Storage.sloadCost (t.warm k), by unfold Storage.sloadCost; split <;> decide,
        by unfold Storage.sloadCost; split <;> decide, ?_⟩
      simp only [Storage.step,step,ok]
      rfl
  case caller =>
    cases run
    refine ⟨2,by decide,by decide,?_⟩
    simp only [Storage.step,step,ok]
    rfl
  all_goals
    first | cases run | cases xs <;> first | contradiction | cases run
    first
    | exact ⟨1,by decide,by decide,Storage.step_next (by simp only [step,ok]; rfl)⟩
    | exact ⟨2,by decide,by decide,Storage.step_next (by simp only [step,ok]; rfl)⟩
    | exact ⟨3,by decide,by decide,Storage.step_next (by simp only [step,ok]; rfl)⟩


theorem Op.simulateAt (m : Bytes) {op : Op} (ok : Region.sees c pc [op.insn] = true)
    (run : op.exec (words i) i e xs t = some (ys,u)) :
    ∃ cost, 0 < cost ∧ Storage.step c i e ⟨pc,xs,m⟩ t =
      .next cost 0 ⟨pc+op.bytes,ys,m⟩ u := by
  obtain ⟨cost,pos,_,step⟩ := op.simulateCap m ok run
  exact ⟨cost,pos,step⟩

theorem Op.simulate {op : Op} (ok : Region.sees c pc [op.insn] = true)
    (run : op.exec (words i) i e xs t = some (ys,u)) :
    ∃ cost, 0 < cost ∧ Storage.step c i e ⟨pc,xs,[]⟩ t =
      .next cost 0 ⟨pc+op.bytes,ys,[]⟩ u :=
  Op.simulateAt [] ok run

inductive Trace where
  | next (op : Op) (tail : Trace)
  | go (dest : Nat) (tail : Trace)
  | branch (dest : Nat) (no yes : Trace)
  | word | revert
  deriving Repr

/-- The destination list is shared and must equal the scanner result. -/
def Trace.check (c : Bytes) (labels : List Nat) : Trace → Nat → Bool
  | .next op tail, pc => Region.sees c pc [op.insn] && tail.check c labels (pc+op.bytes)
  | .go d tail, pc => Region.sees c pc [.op 86] && decide (d ∈ labels) && tail.check c labels d
  | .branch d no yes, pc => Region.sees c pc [.op 87] && decide (d ∈ labels) &&
      no.check c labels (pc+1) && yes.check c labels d
  | .word, pc => wordReturn c pc || shortReply c pc
  | .revert, pc => Region.sees c pc [.op 91,.op 95,.op 95,.op 253] && decide (pc ∈ labels)

def Trace.eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (s : Storage.State) (Q : Post) :
    Trace → List Nat → Storage.State → Prop
  | .next op tail, xs, t =>
    match op.exec data i e xs t with
    | some (ys,u) => if ys.length ≤ 1024 then tail.eval data i e s Q ys u else False
    | none => False
  | .go d tail, k::xs, t =>
    if k = d ∧ xs.length ≤ 1024 then tail.eval data i e s Q xs t else False
  | .branch d no yes, k::x::xs, t =>
    if k = d ∧ xs.length ≤ 1024 then
      (x = 0 → no.eval data i e s Q xs t) ∧ (x ≠ 0 → yes.eval data i e s Q xs t)
    else False
  | .word, [x], t => Q false (write 32 x) t
  | .revert, xs, _ => if xs.length ≤ 1022 then Q true [] s else False
  | _, _, _ => False

/-- Price every reachable branch of a read trace. The two accepted
    one-word returns cost 12 and 13. SLOAD includes a cold access. -/
def Trace.maxGas : Trace → Nat
  | .next op tail => op.maxGas + tail.maxGas
  | .go _ tail => 8 + tail.maxGas
  | .branch _ no yes => 10 + max no.maxGas yes.maxGas
  | .word => 13
  | .revert => 5

theorem Trace.priced {tr : Trace} {labels : List Nat} {cap : Nat}
    (scan : jumpdests c = labels) (ok : tr.check c labels pc = true)
    (p : ReachedFrom o c i e s cap ⟨pc,xs,[]⟩ t) (proof : tr.eval (words i) i e s Q xs t) :
    ∃ b, b ≤ cap + tr.maxGas ∧ ∃ r d u, Q r d u ∧ FinishedFrom o c i e s b r d u := by
  subst labels
  induction tr generalizing pc cap xs t with
  | next op tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next ys u eq =>
      split at proof <;> try contradiction
      next lim =>
        obtain ⟨g,pos,price,step⟩ := Op.simulateCap [] first eq
        obtain ⟨b,bound,done⟩ := ih (ok := last)
          (p.trans (Storage.Path.cons step ⟨pos,lim⟩ (.refl _ _)) price) proof
        exact ⟨b,by rw [maxGas,← Nat.add_assoc]; exact bound,done⟩
  | go d tail ih =>
    cases xs with
    | nil => contradiction
    | cons k xs =>
      simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,room⟩ := h
        rw [maxGas,← Nat.add_assoc]
        exact ih (ok := ok.2) (p.fixed (Storage.Path.ofPure (Checked.jump room ok.1.1 ok.1.2))) proof
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := p.fixed (Storage.Path.ofPure (.cons (Proof.Steps.conditional ok.1.1.1 ok.1.1.2)
          (by simp [room]) (.refl _)))
      by_cases eq : x = 0
      · rw [ite_eq_left eq] at path
        obtain ⟨b,bound,done⟩ := ih (ok := ok.1.2) path (proof.1 eq)
        exact ⟨b,by rw [maxGas]; omega,done⟩
      rw [ite_eq_right eq] at path
      obtain ⟨b,bound,done⟩ := jh (ok := ok.2) path (proof.2 eq)
      exact ⟨b,by rw [maxGas]; omega,done⟩
  | word =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    rcases Bool.or_eq_true_iff.mp ok with fixed | sized
    · exact ⟨cap+13,Nat.le_refl _,_,_,_,proof,p.reply (len:=0) (fee:=6) (tail:=[]) fixed rfl rfl
        (by simp [put,slice]) (Nat.le_refl _)⟩
    exact ⟨cap+12,by rw [maxGas]; omega,_,_,_,proof,answeredShort p sized⟩
  | revert =>
    rw [eval] at proof
    split at proof <;> try contradiction
    next lim => exact ⟨cap+5,Nat.le_refl _,_,_,_,proof,p.abort ok lim (Nat.le_refl _)⟩

theorem Trace.sound {tr : Trace} {labels : List Nat} {cap : Nat}
    (scan : jumpdests c = labels) (ok : tr.check c labels pc = true)
    (p : ReachedFrom o c i e s cap ⟨pc,xs,[]⟩ t) (proof : tr.eval (words i) i e s Q xs t) :
    ∃ b r d u, Q r d u ∧ FinishedFrom o c i e s b r d u := by
  obtain ⟨b,_,r,d,u,h⟩ := priced scan ok p proof
  exact ⟨b,r,d,u,h⟩

end FormalEVM.IR.Auto.WP
