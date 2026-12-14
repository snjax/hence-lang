import FormalEVM.IR.Auto.Remote.Local
import FormalEVM.Proof.Library

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1200000

/- Word-indexed scratch memory. `get` commutes with growth. Rewriting a read
    through stores requires only comparing indices, regardless of the gap.
    Expansion and its gas remain visible to the byte machine on both opcodes. -/
namespace Sparse

def get (ws : List Nat) (k : Nat) := ws[k]?.getD 0

def extend (ws : List Nat) (k : Nat) :=
  ws ++ List.replicate (k+1-ws.length) 0

def put (ws : List Nat) (k v : Nat) := (extend ws k).set k v

@[simp] theorem length_extend (ws : List Nat) (k : Nat) :
    (extend ws k).length = max ws.length (k+1) := by
  simp only [extend,List.length_append,List.length_replicate]
  omega

@[simp] theorem length_put (ws : List Nat) (k v : Nat) :
    (put ws k v).length = max ws.length (k+1) := by simp [put]

theorem extend_eq {ws : List Nat} {k : Nat} (inside : k < ws.length) :
    extend ws k = ws := by simp [extend,Nat.sub_eq_zero_of_le inside]

@[simp] theorem get_nil (k : Nat) : get [] k = 0 := rfl

@[simp] theorem get_extend (ws : List Nat) (k i : Nat) :
    get (extend ws k) i = get ws i := by
  by_cases hi : i < ws.length
  · simp [get,extend,List.getElem?_append_left hi]
  · have large := Nat.le_of_not_lt hi
    simp only [get,extend,List.getElem?_append_right large,List.getElem?_replicate,
      List.getElem?_eq_none large]
    split <;> rfl

@[simp] theorem get_put (ws : List Nat) (k v i : Nat) :
    get (put ws k v) i = if k = i then v else get ws i := by
  have valid : k < (extend ws k).length := by rw [length_extend]; omega
  rw [put,get,List.getElem?_set,ite_eq_left valid]
  split
  · rfl
  · exact get_extend ws k i

theorem put_get (ws : List Nat) (k : Nat) : put ws k (get ws k) = extend ws k := by
  have valid : k < (extend ws k).length := by rw [length_extend];omega
  have eq : get ws k = (extend ws k)[k] := by
    rw [← get_extend ws k k]
    simp only [get,List.getElem?_eq_getElem valid,Option.getD_some]
  rw [put,eq,List.set_getElem_self]

theorem put_inside {ws : List Nat} {k : Nat} (inside : k ≤ ws.length) (v : Nat) :
    put ws k v = putWord ws k v := by
  by_cases last : k = ws.length
  · subst k
    rw [put,extend,Nat.add_sub_cancel_left]
    rw [List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self,putWord,ite_eq_left rfl]
    rfl
  · rw [put,extend_eq (by omega),putWord,ite_eq_right last]

@[simp] theorem put_nil_zero (v : Nat) : put [] 0 v = [v] := rfl

@[simp] theorem put_cons_zero (w v : Nat) (ws : List Nat) :
    put (w::ws) 0 v = v::ws := by
  rw [put,extend_eq (by simp)]
  rfl

@[simp] theorem put_cons_next (w v k : Nat) (ws : List Nat) :
    put (w::ws) (k+1) v = w :: put ws k v := by simp [put,extend]

@[simp] theorem get_cons_zero (w : Nat) (ws : List Nat) : get (w::ws) 0 = w := rfl

@[simp] theorem get_cons_next (w k : Nat) (ws : List Nat) :
    get (w::ws) (k+1) = get ws k := by simp [get]

private theorem zeros (k : Nat) : payload (List.replicate k 0) = List.replicate (32*k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,Nat.mul_succ,Nat.add_comm _ 32]
    change EVM.write 32 0 ++ payload (List.replicate k 0) = _
    rw [ih,show EVM.write 32 0 = List.replicate 32 0 from rfl,List.replicate_append_replicate]

theorem put_payload (ws : List Nat) (k v : Nat) :
    EVM.put (payload ws) (32*k) (EVM.write 32 v) = payload (put ws k v) := by
  by_cases hx : k ≤ ws.length
  · rw [put_inside hx,put_word ws k v hx]
  have len : (ws ++ List.replicate (k-ws.length) 0).length = k := by simp; omega
  have out : (payload ws).length ≤ 32*k := by rw [payload_size];omega
  have edge : put ws k v = (ws ++ List.replicate (k-ws.length) 0) ++ [v] := by
    rw [put,extend,show k+1-ws.length = k-ws.length+1 by omega,List.replicate_succ',
      ←List.append_assoc,List.set_append_right _ _ (Nat.le_of_eq len),len,Nat.sub_self]
    rfl
  rw [edge,EVM.put,ite_eq_right (by exact Bool.false_ne_true),slice,List.drop_zero,List.take_of_length_le out,
    List.drop_eq_nil_of_le (by omega),List.append_nil,payload_size,←Nat.mul_sub,←zeros]
  unfold payload
  rw [List.flatMap_append,List.flatMap_append]
  simp

theorem dropped (ws : List Nat) (k : Nat) :
    (payload ws).drop (32*k) = payload (ws.drop k) := by
  induction k generalizing ws with
  | zero => simp
  | succ k ih =>
    cases ws with
    | nil => simp [payload]
    | cons v ws =>
      rw [Nat.mul_succ,Nat.add_comm _ 32,←List.drop_drop]
      change ((EVM.write 32 v ++ payload ws).drop 32).drop (32*k) = _
      rw [show (EVM.write 32 v ++ payload ws).drop 32 = payload ws by
        simpa only [write_length] using List.drop_left (l₁ := EVM.write 32 v) (l₂ := payload ws)]
      exact ih ws

theorem load_payload (ws : List Nat) (k : Nat) :
    EVM.read 32 ((payload ws).drop (32*k)) = get ws k % modulus ∧
    EVM.put (payload ws) (32*k) (slice (payload ws) (32*k) 32) = payload (extend ws k) := by
  have index : get ws k = get (ws.drop k) 0 := by simp [get]
  have read : EVM.read 32 (payload (ws.drop k)) = get ws k % modulus ∧
      slice (payload ws) (32*k) 32 = EVM.write 32 (get ws k) := by
    rw [slice,dropped,index]
    cases ws.drop k with
    | nil => exact ⟨rfl,rfl⟩
    | cons v vs =>
      have cut : (EVM.write 32 v ++ payload vs).take 32 = EVM.write 32 v := by
        simpa only [write_length] using List.take_left (l₁ := EVM.write 32 v) (l₂ := payload vs)
      change EVM.read 32 (EVM.write 32 v ++ payload vs) = v % modulus ∧
          _ = EVM.write 32 v
      rw [Proof.Inline.read_prefix,read_write,show payload (v::vs) = EVM.write 32 v ++ payload vs from rfl,
        cut,write_length,Nat.sub_self,List.replicate_zero,List.append_nil]
      exact ⟨rfl,rfl⟩
  rw [dropped,read.2,put_payload,put_get]
  exact ⟨read.1,rfl⟩

end Sparse

variable {j : State} {f : World.Frame} {held : Bool} {transport : Transport}
  {pc k v : Nat} {xs ws : List Nat} {t : Storage.State}

theorem Through.storeWord
    (tail : Through j f held transport (pc+1) xs (Sparse.put ws k v) t)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0x52)
    (room : xs.length ≤ 1024) :
    Through j f held transport pc (32*k::v::xs) ws t := by
  refine tail.pureOp (g := 3 + expand (payload ws) (32*k) 32) ?_ (by omega) room
  simp only [EVM.step,op,Sparse.put_payload]

theorem Through.loadWord
    (tail : Through j f held transport (pc+1) (Sparse.get ws k % modulus :: xs) (Sparse.extend ws k) t)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0x51)
    (room : xs.length < 1024) :
    Through j f held transport pc (32*k::xs) ws t := by
  refine tail.pureOp (g := 3 + expand (payload ws) (32*k) 32) ?_ (by omega) room
  obtain ⟨read,mem⟩ := Sparse.load_payload ws k
  simp only [EVM.step,op,read,mem]

/-- Alignment is checked on the actual stack operand, even for a computed
    address. No truncation or rounding down of a misaligned access. -/
theorem Through.loadAligned {off : Nat}
    (tail : Through j f held transport (pc+1) (Sparse.get ws (off / 32) % modulus :: xs)
       (Sparse.extend ws (off / 32)) t)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0x51)
    (aligned : off % 32 = 0) (room : xs.length < 1024) :
    Through j f held transport pc (off::xs) ws t := by
  have eq : 32 * (off / 32) = off := by omega
  simpa only [eq] using tail.loadWord op room

theorem Through.storeAligned {off : Nat}
    (tail : Through j f held transport (pc+1) xs (Sparse.put ws (off / 32) v) t)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0x52)
    (aligned : off % 32 = 0) (room : xs.length ≤ 1024) :
    Through j f held transport pc (off::v::xs) ws t := by
  have eq : 32 * (off / 32) = off := by omega
  simpa only [eq] using tail.storeWord op room

end FormalEVM.IR.Auto.FrameProof.Remote
