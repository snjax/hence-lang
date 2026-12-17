import FormalEVM.IR.Auto.Emit
import FormalEVM.IR.Auto.Arithmetic

/-! A memory path with checked side exits. Both the fall-through and
the revert destination are checked on the actual image. The success
continuation keeps memory, storage and stack, even across several guards. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM World.Execution WP
set_option maxHeartbeats 1200000

inductive MemoryOp where
  | step (op : EmitOp)
  | deny (dest : Nat)
  | calc (op : Checked.Bin) (reject : Nat)
  /-- JUMPI jumps to `yes`. The remaining instructions are its fall-through. -/
  | branch (dest : Nat) (yes : List MemoryOp)
  deriving Repr

abbrev MemoryPath := List MemoryOp

namespace MemoryPath

/-- The nested list recursor, specialized to paths. Each JUMPI has two
independently verified continuations, both starting with the same memory. -/
@[elab_as_elim]
theorem induct {motive : MemoryPath → Prop}
    (nil : motive [])
    (step : ∀ op ops, motive ops → motive (.step op :: ops))
    (calcOp : ∀ op reject ops, motive ops → motive (.calc op reject :: ops))
    (deny : ∀ d ops, motive ops → motive (.deny d :: ops))
    (branch : ∀ d yes no, motive no → motive yes → motive (.branch d yes :: no)) :
    ∀ ops : MemoryPath, motive ops :=
  MemoryOp.rec_1 (motive_1 := fun op => ∀ ops, motive ops → motive (op :: ops))
    (motive_2 := motive) step deny calcOp
    (fun d yes ih no h => branch d yes no h ih) nil (fun _ _ h ih => h _ ih)

-- Use structural recursion on both List and MemoryOp to keep reduction
-- by the kernel and by the native checker on exactly the same definition.
mutual
def check (c : Bytes) (labels : List Nat) (held ack : Bool) : MemoryPath → Nat → Bool
  | [], pc => Region.sees c pc (finishOps held ack)
  | .step op :: ops, pc => op.check c labels pc && check c labels held ack ops (op.after pc)
  | .calc op reject :: ops, pc =>
    Arithmetic.check c labels pc reject op && check c labels held ack ops (Arithmetic.nextPC pc reject op)
  | .deny d :: ops, pc =>
    Region.sees c pc [.op 87] && decide (d ∈ labels) &&
      Region.sees c d [.op 91,.op 95,.op 95,.op 253] && check c labels held ack ops (pc+1)

  | b :: ops, pc =>
    Region.sees c pc [.op 87] && check c labels held ack ops (pc+1) &&
      checkBranch c labels held ack b
termination_by structural ops _ => ops

def checkBranch (c : Bytes) (labels : List Nat) (held ack : Bool) : MemoryOp → Bool
  | .branch d yes => decide (d ∈ labels) && check c labels held ack yes d
  | _ => false
termination_by structural op => op
end

mutual
def eval (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (s : Storage.State) (Q : LocalPost) :
    MemoryPath → List Nat → Storage.State → List Nat → Prop
  | [], xs, t, _ => if xs.length ≤ 1022 then Q false t else False
  | .step op :: ops, xs, t, ws =>
    op.eval data i e time (eval data i e time s Q ops) xs t ws
  | .calc op _ :: ops, x::y::xs, t, ws =>
    Arithmetic.eval op x y xs (Q true s) (fun ys => eval data i e time s Q ops ys t ws)
  | .deny d :: ops, k::v::xs, t, ws =>
    if k = d ∧ xs.length ≤ 1022 then
      (v = 0 → eval data i e time s Q ops xs t ws) ∧ (v ≠ 0 → Q true s)
    else False
  | b :: ops, k::v::xs, t, ws =>
    if xs.length ≤ 1024 then
      (v = 0 → eval data i e time s Q ops xs t ws) ∧
        evalBranch data i e time s Q b k v xs t ws
    else False
  | _, _, _, _ => False
termination_by structural ops _ _ _ => ops

def evalBranch (data : Nat → Nat) (i : Input) (e : Storage.Env) (time : Nat)
    (s : Storage.State) (Q : LocalPost) :
    MemoryOp → Nat → Nat → List Nat → Storage.State → List Nat → Prop
  | .branch d yes, k, v, xs, t, ws => k = d ∧ (v ≠ 0 → eval data i e time s Q yes xs t ws)
  | _, _, _, _, _, _ => False
termination_by structural op _ _ _ _ _ => op
end

theorem sound {ops : MemoryPath} {held ack : Bool} {j : State} {f : World.Frame}
    {pc : Nat} {xs ws : List Nat} {t : Storage.State} {Q : LocalPost}
    (free : j.ledger.state.transient f.owner 0 = 0) (rw : f.readOnly = false)
    (ok : check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) held ack ops pc = true)
    (proof : eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val (project j f.owner) Q ops xs t ws) :
    AtMem j f pc xs t ws Q held ack := by
  induction ops using MemoryPath.induct generalizing pc xs t ws with
  | nil =>
    rw [check] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact finishLocal free rw ok (by assumption) proof
  | step op ops ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    exact EmitOp.sound (op := op) rw first proof (fun _ _ _ h => ih last h)
  | calcOp op reject ops ih =>
    rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval] at proof
    apply Arithmetic.paths (World.Pure.input f) (payload ws) first proof
    · intro paid ys path guard limit refused
      exact Suffix.pure (j := inside held j f t) (f := f) (AtMem.revert (ws := ws) guard limit refused) path
    · intro paid ys path value
      exact Suffix.pure (j := inside held j f t) (f := f) (ih last value) path
  | deny d ops ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    rcases xs with _|⟨k,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at first
    rw [eval] at proof
    split at proof <;> try contradiction
    next h =>
      obtain ⟨rfl,room⟩ := h
      have path := Proof.Steps.conditional (i := World.Pure.input f)
        (s := xs) (x := v) (mem := payload ws) first.1.1 first.1.2
      by_cases eq : v = 0
      · rw [ite_eq_left eq] at path
        exact (ih last (proof.1 eq)).pureOp path (by decide) (by omega)
      rw [ite_eq_right eq] at path
      refine AtMem.pureOp ?_ path (by decide) (by omega)
      exact AtMem.revert ⟨first.2.1,first.2.2.1,first.2.2.2.1,first.2.2.2.2⟩ room (proof.2 eq)
  | branch d yes no ih jh =>
    rcases xs with _|⟨k,_|⟨v,xs⟩⟩ <;> try contradiction
    simp only [check, checkBranch, Region.sees, Bool.and_eq_true, decide_eq_true_eq, and_true] at ok
    simp only [eval, evalBranch] at proof
    split at proof <;> try contradiction
    next room =>
      obtain ⟨fall,rfl,jump⟩ := proof
      have path := Proof.Steps.conditional (i := World.Pure.input f)
        (s := xs) (x := v) (mem := payload ws) ok.1.1 ok.2.1
      by_cases eq : v = 0
      · rw [ite_eq_left eq] at path
        exact (ih ok.1.2 (fall eq)).pureOp path (by decide) room
      rw [ite_eq_right eq] at path
      exact (jh ok.2.2 (jump eq)).pureOp path (by decide) room

end MemoryPath
end FormalEVM.IR.Auto.FrameProof
