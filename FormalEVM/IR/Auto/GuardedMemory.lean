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
  deriving Repr

abbrev MemoryPath := List MemoryOp

namespace MemoryPath
def check (c : Bytes) (labels : List Nat) (held ack : Bool) : MemoryPath → Nat → Bool
  | [], pc => Region.sees c pc (finishOps held ack)
  | .step op :: ops, pc => op.check c labels pc && check c labels held ack ops (op.after pc)
  | .calc op reject :: ops, pc =>
    Arithmetic.check c labels pc reject op && check c labels held ack ops (Arithmetic.nextPC pc reject op)
  | .deny d :: ops, pc =>
    Region.sees c pc [.op 87] && decide (d ∈ labels) &&
      Region.sees c d [.op 91,.op 95,.op 95,.op 253] && check c labels held ack ops (pc+1)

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
  | _, _, _, _ => False

theorem sound {ops : MemoryPath} {held ack : Bool} {j : State} {f : World.Frame}
    {pc : Nat} {xs ws : List Nat} {t : Storage.State} {Q : LocalPost}
    (free : j.ledger.state.transient f.owner 0 = 0) (rw : f.readOnly = false)
    (ok : check (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) held ack ops pc = true)
    (proof : eval (words (World.Pure.input f)) (World.Pure.input f) (context j f)
      j.ledger.state.timestamp.val (project j f.owner) Q ops xs t ws) :
    AtMem j f pc xs t ws Q held ack := by
  induction ops generalizing pc xs t ws with
  | nil =>
    rw [check] at ok
    rw [eval] at proof
    split at proof <;> try contradiction
    exact finishLocal free rw ok (by assumption) proof
  | cons op ops ih =>
    cases op with
    | step op =>
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
      exact EmitOp.sound (op := op) rw first proof (fun _ _ _ h => ih last h)
    | «calc» op reject =>
      rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
      rw [eval] at proof
      apply Arithmetic.paths (World.Pure.input f) (payload ws) first proof
      · intro paid ys path guard limit refused
        exact Suffix.pure (j := inside held j f t) (f := f) (AtMem.revert (ws := ws) guard limit refused) path
      · intro paid ys path value
        exact Suffix.pure (j := inside held j f t) (f := f) (ih last value) path
    | deny d =>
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

end MemoryPath
end FormalEVM.IR.Auto.FrameProof
