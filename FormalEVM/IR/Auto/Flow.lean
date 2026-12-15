import FormalEVM.IR.Auto.Arithmetic
import FormalEVM.IR.Auto.GuardedMemory
import FormalEVM.IR.Auto.Kernel
namespace FormalEVM.IR.Auto.FrameProof
open EVM World.Execution WP

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

inductive Flow where
  | next (op : Op) (tail : Flow)
  | go (dest : Nat) (tail : Flow)
  | branch (dest : Nat) (no yes : Flow)
  | store (tail : Flow)
  | xor (tail : Flow)
  | clock (tail : Flow)
  /-- A single event-IR instruction that leaves memory empty, before a branch. -/
  | pre (op : EmitOp) (tail : Flow)
  | invoke (kernel : Kernel) (ret : Nat) (tail : Flow)
  | calc (op : Checked.Bin) (reject : Nat) (tail : Flow)
  | emit (ops : Emit)
  | memory (ops : MemoryPath)
  | done | revert
  deriving Repr

def Flow.check (c : Bytes) (labels : List Nat) (held ack : Bool) : Flow → Nat → Bool
  | .next op tail, pc => Region.sees c pc [op.insn] && tail.check c labels held ack (pc+op.bytes)
  | .go d tail, pc => Region.sees c pc [.op 86] && decide (d ∈ labels) && tail.check c labels held ack d
  | .branch d no yes, pc => Region.sees c pc [.op 87] && decide (d ∈ labels) &&
      no.check c labels held ack (pc+1) && yes.check c labels held ack d
  | .store tail, pc => Region.sees c pc [.op 85] && tail.check c labels held ack (pc+1)
  | .xor tail, pc => Region.sees c pc [.op 24] && tail.check c labels held ack (pc+1)
  | .clock tail, pc => Region.sees c pc [.op 66] && tail.check c labels held ack (pc+1)
  | .pre op tail, pc => op.check c labels pc && tail.check c labels held ack (op.after pc)
  | .invoke kernel ret tail, pc => kernel.check c labels pc ret && tail.check c labels held ack ret
  | .calc op reject tail, pc => Arithmetic.check c labels pc reject op &&
      tail.check c labels held ack (Arithmetic.nextPC pc reject op)
  | .memory ops, pc => ops.check c labels held ack pc
  | .emit ops, pc => ops.check c labels held ack pc
  | .done, pc => Region.sees c pc (finishOps held ack)
  | .revert, pc => Region.sees c pc [.op 91,.op 95,.op 95,.op 253]

def Flow.eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (s : Storage.State) (Q : LocalPost) : Flow → List Nat → Storage.State → Prop
  | .next op tail, xs, t =>
    match op.exec data i e xs t with
    | some (ys,u) => if ys.length ≤ 1024 then tail.eval data i e time s Q ys u else False
    | none => False
  | .go d tail, k::xs, t =>
    if k = d ∧ xs.length ≤ 1024 then tail.eval data i e time s Q xs t else False
  | .branch d no yes, k::x::xs, t =>
    if k = d ∧ xs.length ≤ 1024 then
      (x = 0 → no.eval data i e time s Q xs t) ∧ (x ≠ 0 → yes.eval data i e time s Q xs t)
    else False
  | .store tail, k::v::xs, t =>
    if xs.length ≤ 1024 then tail.eval data i e time s Q xs (t.store e k v) else False
  | .xor tail, x::y::xs, t =>
    if xs.length < 1024 then tail.eval data i e time s Q ((x ^^^ y)::xs) t else False
  | .clock tail, xs, t =>
    if xs.length < 1024 then tail.eval data i e time s Q (time::xs) t else False
  | .pre op tail, xs, t =>
    op.eval data i e time (fun ys u ws => ws = [] ∧ tail.eval data i e time s Q ys u) xs t []
  | .invoke kernel ret tail, xs, t =>
    kernel.eval ret xs (Q true s) (fun ys => tail.eval data i e time s Q ys t)
  | .calc op _ tail, x::y::xs, t =>
    Arithmetic.eval op x y xs (Q true s) (fun ys => tail.eval data i e time s Q ys t)
  | .memory ops, xs, t => ops.eval data i e time s Q xs t []
  | .emit ops, xs, t => ops.eval data i e time Q xs t
  | .done, xs, t => if xs.length ≤ 1022 then Q false t else False
  | .revert, xs, _ => if xs.length ≤ 1022 then Q true s else False
  | _, _, _ => False


variable {held ack : Bool} {j : State} {f : World.Frame} {pc : Nat} {xs labels : List Nat}
    {t : Storage.State} {Q : LocalPost} {c : Bytes} {tr : Flow}

def Models (j : State) (f : World.Frame) (Q : LocalPost) (tr : Flow)
    (xs : List Nat) (t : Storage.State) :=
  tr.eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
    j.ledger.state.timestamp.val (project j f.owner) Q xs t

theorem Flow.sound (img : j.ledger.code f.codeAt = c) (scan : jumpdests c = labels)
    (free : j.ledger.state.transient f.owner 0 = 0) (rw : f.readOnly = false)
    (ok : tr.check c labels held ack pc = true) (proof : Models j f Q tr xs t) : At j f pc xs t Q held ack := by
  subst c labels
  unfold Models at proof
  induction tr generalizing pc xs t with
  | next op tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next ys u eq =>
      split at proof <;> try contradiction
      next lim =>
        obtain ⟨g,pos,step⟩ := Op.simulate first eq
        exact (ih (ok := last) proof).localOp step pos lim
  | go d tail ih =>
    cases xs with
    | nil => contradiction
    | cons k xs =>
      simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
      rw [eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,room⟩ := h
        exact Suffix.pure (j := inside held j f t) (f := f) (ih (ok := ok.2) proof)
          (Checked.jump room ok.1.1 ok.1.2)
  | branch d no yes ih jh =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := World.Pure.input f)
        (s := xs) (x := x) (mem := []) ok.1.1.1 ok.1.1.2
      by_cases eq : x = 0
      · rw [ite_eq_left eq] at path
        exact (ih (ok := ok.1.2) (proof.1 eq)).pureOp path (by decide) room
      rw [ite_eq_right eq] at path
      exact (jh (ok := ok.2) (proof.2 eq)).pureOp path (by decide) room
  | store tail ih =>
    rcases xs with _|⟨k,_|⟨x,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact At.store rw ok.1 (by assumption) (ih (ok := ok.2) proof)
  | xor tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    refine (ih (ok := ok.2) proof).pureOp (g := 3) ?_ (by decide) (by assumption)
    simp only [EVM.step,ok.1]
  | clock tail ih =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact At.clock ok.1 (by assumption) (ih (ok := ok.2) proof)
  | pre op tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    let rest := fun ys u ws => ws = ([] : List Nat) ∧
      tail.eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
        j.ledger.state.timestamp.val (project j f.owner) Q ys u
    refine EmitOp.sound (op := op) (ws := []) (tail := rest) rw first proof ?_
    rintro ys u ws ⟨rfl,h⟩
    exact ih (ok := last) h
  | invoke kernel ret tail ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    apply Kernel.resume (World.Pure.input f) [] first proof
    · intro paid ys path deny lim bad
      exact Suffix.pure (j := inside held j f t) (f := f) (At.revert deny lim bad) path
    · intro paid ys path model
      exact Suffix.pure (j := inside held j f t) (f := f) (ih (ok := last) model) path
  | «calc» op reject tail ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    exact Arithmetic.resume first proof (fun ys h => ih (ok := last) h)
  | memory ops => exact MemoryPath.sound (ops := ops) (ws := []) free rw ok proof
  | emit ops => exact Emit.sound (ops := ops) free rw ok proof
  | done =>
    rw [check] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact finishLocal free rw ok (by assumption) proof
  | revert =>
    simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact At.revert ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩ (by assumption) proof

end FormalEVM.IR.Auto.FrameProof
