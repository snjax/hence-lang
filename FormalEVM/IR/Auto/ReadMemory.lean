import FormalEVM.IR.Auto.Remote.Segment

/-! Byte replay for static reads using the same memory words and symbolic
opcodes as local updates. Only the read-only fragment is accepted. -/
namespace FormalEVM.IR.Auto.FrameProof.ReadMemory
open EVM WP
set_option maxHeartbeats 1200000

def safe : EmitOp → Bool
  | .next _ | .go _ | .mstore | .bor | .inv | .shl | .hashPair | .msize => true
  | _ => false

def check (c : Bytes) (labels : List Nat) : Emit → Nat → Bool
  | [], pc => wordReturn c pc
  | op::ops, pc =>
    safe op && op.check c labels pc && check c labels ops (op.after pc)

def eval (w : Nat → Nat) (i : Input) (e : Storage.Env) (Q : WP.Post) :
    Emit → List Nat → Storage.State → List Nat → Prop
  | [], [x], t, [_,_] => Q false (write 32 x) t
  | op::ops, xs, t, ws => op.eval w i e 0 (eval w i e Q ops) xs t ws
  | _, _, _, _ => False

/-- MSTORE appends exactly one word here. Only the incremental cost is due. -/
def charge (n : Nat) : EmitOp → Nat
  | .mstore => 3 + (memCost (32*n+32) - memCost (32*n))
  | op => Remote.emitLimit n op

/-- A checked word return starts with two allocated words and costs 10. -/
def maxGas : Nat → Emit → Nat
  | _, [] => 10
  | n, op::ops => charge n op + maxGas (Remote.emitWords n op) ops

theorem return_le (n : Nat) (ops : Emit) : 10 ≤ maxGas n ops := by
  induction ops generalizing n with
  | nil => exact Nat.le_refl _
  | cons op ops ih => exact Nat.le_trans (ih _) (Nat.le_add_left _ _)

variable {c : Bytes} {i : Input} {e : Storage.Env} {o : Frame} {s t : Storage.State}
    {labels xs ws : List Nat} {Q : WP.Post} {pc cap : Nat} {ops : Emit}

theorem priced (scan : jumpdests c = labels) (ok : check c labels ops pc = true)
    (p : ReachedFrom o c i e s cap ⟨pc,xs,payload ws⟩ t)
    (proof : eval (words i) i e Q ops xs t ws) :
    ∃ r d u, Q r d u ∧ FinishedFrom o c i e s (cap + maxGas ws.length ops) r d u := by
  induction ops generalizing pc cap xs t ws with
  | nil =>
    rcases xs with _|⟨x,_|⟨_,_⟩⟩ <;> try contradiction
    rcases ws with _|⟨a,_|⟨b,_|⟨_,_⟩⟩⟩ <;> try contradiction
    refine ⟨_,_,_,proof,p.reply (len := 64) (fee := 3) (tail := write 32 b)
      ok (by simp) (by decide) ?_ (Nat.le_refl _)⟩
    simp only [payload,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  | cons op ops ih =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨⟨allowed,seen⟩,rest⟩ := ok
    rw [eval] at proof
    rw [maxGas, ← Nat.add_assoc]
    cases op <;> try contradiction
    case next op =>
      rw [EmitOp.eval] at proof
      split at proof <;> try contradiction
      next ys u eq =>
        split at proof <;> try contradiction
        next lim =>
          obtain ⟨g,pos,price,step⟩ := Op.simulateCap (payload ws) (op := op) seen eq
          exact ih rest (p.trans (Storage.one step ⟨pos,lim⟩) price) proof
    all_goals
      simp only [EmitOp.check,Region.sees,Bool.and_eq_true,decide_eq_true_eq,and_true] at seen
    case go d =>
      rcases xs with _|⟨k,xs⟩ <;> try contradiction
      rw [EmitOp.eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,lim⟩ := h
        refine ih (xs := xs) (t := t) (ws := ws) rest (p.fixed (Storage.one
          (g := 8) (Storage.step_next ?_) ⟨by decide,lim⟩)) proof
        rw [← scan] at seen
        simp only [EVM.step,seen.1,ite_eq_left seen.2,EmitOp.after]
    case bor | shl | inv =>
      rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
      all_goals
        rw [EmitOp.eval] at proof
        split at proof <;> try contradiction
        refine ih (t := t) (ws := ws) rest (p.fixed (Storage.one (g := 3) (Storage.step_next
          ?_) ⟨by decide,?_⟩)) proof
        · simp only [EVM.step,seen]; rfl
        · assumption
    case msize =>
      rw [EmitOp.eval] at proof
      split at proof <;> try contradiction
      exact ih (ws := ws) rest (p.fixed (Storage.one (g := 2) (Storage.step_next (payload_msize seen))
        ⟨by decide,by simp; omega⟩)) proof
    case hashPair =>
      rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
      rcases ws with _|⟨a,_|⟨b,_|⟨_,_⟩⟩⟩ <;> try contradiction
      rw [EmitOp.eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,rfl,room⟩ := h
        refine ih (ws := [a,b]) (xs := keccak (write 32 a ++ write 32 b)::xs)
          (t := t) rest (p.fixed (Storage.one (g := 42) ?_ ⟨by decide, by simp; omega⟩)) proof
        simp only [payload,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        exact Storage.hashPair seen
    case mstore =>
      rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> try contradiction
      rw [EmitOp.eval] at proof
      split at proof <;> try contradiction
      next h =>
        obtain ⟨rfl,lim⟩ := h
        have len : (ws ++ [y]).length = Remote.emitWords ws.length .mstore := by simp [Remote.emitWords]
        rw [← len]
        refine ih (ws := ws++[y]) (xs := xs) (t := t) rest (p.trans (Storage.one
          (g := 3 + expand (payload ws) (32*ws.length) 32) (Storage.step_next ?_)
          ⟨by omega,lim⟩) (by simp [expand,charge])) proof
        simp only [EVM.step,seen,payload_store,EmitOp.after]

theorem sound (scan : jumpdests c = labels) (ok : check c labels ops pc = true)
    (p : ReachedFrom o c i e s cap ⟨pc,xs,payload ws⟩ t)
    (proof : eval (words i) i e Q ops xs t ws) :
    ∃ b r d u, Q r d u ∧ FinishedFrom o c i e s b r d u := by
  exact ⟨_, priced scan ok p proof⟩

end FormalEVM.IR.Auto.FrameProof.ReadMemory
