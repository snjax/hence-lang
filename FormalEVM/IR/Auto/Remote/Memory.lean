import FormalEVM.IR.Auto.EmitMemory
import FormalEVM.World.StaticExact
import FormalEVM.Proof.WireWords
import FormalEVM.DSL.Fixed.Protocol

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- All inputs and outputs of this profile are static ABI products. An input
    occupies one selector and either zero or more complete words. -/
def calldata (req : Request) : EVM.Bytes := EVM.write 4 (methodID req.method.canonical) ++ payload req.args

def putWord (ws : List Nat) (k v : Nat) :=
  if k = ws.length then ws ++ [v] else ws.set k v

theorem put_word (ws : List Nat) (k v : Nat) (bound : k ≤ ws.length) :
    put (payload ws) (32*k) (EVM.write 32 v) = payload (putWord ws k v) := by
  by_cases h : k = ws.length
  · simp only [putWord,h,↓reduceIte,payload_store]
  rw [putWord,ite_eq_right h]
  have splice : ws.set k v = ws.take k ++ v::ws.drop (k+1) := by
    induction ws generalizing k with
    | nil => simp at bound; contradiction
    | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.length_cons,Nat.succ_le_succ_iff,Nat.succ_inj] at bound h
        simp [ih k bound h]
  have parts (n : Nat) (hn : n ≤ ws.length) :
      (payload ws).take (32*n) = payload (ws.take n) ∧
      (payload ws).drop (32*n) = payload (ws.drop n) := by
    have eq : payload ws = payload (ws.take n) ++ payload (ws.drop n) := by
      simp only [payload,←List.flatMap_append,List.take_append_drop]
    have len : (payload (ws.take n)).length = 32*n := by simp [Nat.min_eq_left hn]
    rw [eq,←len,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩
  have head := (parts k bound).1
  have tail := (parts (k+1) (by omega)).2
  rw [Nat.mul_add,Nat.mul_one] at tail
  have len : (payload (ws.take k)).length = 32*k := by simp [Nat.min_eq_left bound]
  simp only [put,show (EVM.write 32 v).isEmpty = false from rfl,Bool.false_eq_true,↓reduceIte,
    slice,List.drop_zero,head,len,Nat.sub_self,List.replicate_zero,List.append_nil,
    write_length,tail,splice]
  simp [payload,List.append_assoc]

theorem packed (tag : Nat) (args : List Nat) :
    (payload (tag::args)).drop 28 = EVM.write 4 tag ++ payload args := by
  rw [show payload (tag::args) = EVM.write 32 tag ++ payload args from rfl,
    List.drop_append,write_length]
  rfl

variable {p : Process} {tag : Nat} {args : List Nat} {ex : Exit}

theorem overwritten (memory : p.cpu.memory = payload (tag::args)) (full : 32 ≤ (Calls.data ex).length) :
    StaticRead.memory p ex = payload (EVM.read 32 (Calls.data ex)::args) := by
  have eq : StaticRead.buffer p = p.cpu.memory := by
    rw [StaticRead.buffer_eq]
    have len : p.cpu.memory.length = 32*(tag::args).length := by rw [memory,payload_size]
    rw [len,show EVM.words (32*(tag::args).length) = (tag::args).length by unfold EVM.words;omega]
    simp
  rw [StaticRead.memory,eq,memory,← writeRead full]
  exact put_word (tag::args) 0 _ (by simp)

end FormalEVM.IR.Auto.FrameProof.Remote
