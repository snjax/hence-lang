import Frame
import Ethereum.Theory.OpcodeLemmas

namespace FormalEVM.Bridge
open Ethereum (State UInt256)
open FormalEVM.EVM

/-- Opcode and number of required stack words. -/
inductive Arithmetic : UInt8 → Nat → Prop where
  | add : Arithmetic 0x01 2
  | mul : Arithmetic 0x02 2
  | sub : Arithmetic 0x03 2
  | div : Arithmetic 0x04 2
  | rem : Arithmetic 0x06 2
  | ternary : Arithmetic 0x09 3
  | lt : Arithmetic 0x10 2
  | gt : Arithmetic 0x11 2
  | equal : Arithmetic 0x14 2
  | zero : Arithmetic 0x15 1
  | band : Arithmetic 0x16 2
  | bor : Arithmetic 0x17 2
  | bxor : Arithmetic 0x18 2
  | invert : Arithmetic 0x19 1
  | byte : Arithmetic 0x1a 2
  | left : Arithmetic 0x1b 2
  | right : Arithmetic 0x1c 2

/-- Side conditions about local data only. The operand values are unrestricted. -/
def Eligible (code : Bytes) (f : Frame) : Prop :=
  ∃ op n, Arithmetic op n ∧ code[f.pc]? = some op ∧ n ≤ f.stack.length

private theorem unary {st : List UInt256} (h : 1 ≤ st.length) :
    ∃ a t, st = a::t := by
  cases st with
  | nil => contradiction
  | cons a t => exact ⟨a,t,rfl⟩

private theorem binary {st : List UInt256} (h : 2 ≤ st.length) :
    ∃ a b t, st = a::b::t := by
  obtain ⟨a,t,rfl⟩ := unary (st := st) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨b,t,rfl⟩ := unary (st := t) (by omega)
  exact ⟨a,b,t,rfl⟩

private theorem ternary {st : List UInt256} (h : 3 ≤ st.length) :
    ∃ a b c t, st = a::b::c::t := by
  obtain ⟨a,t,rfl⟩ := unary (st := st) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨b,c,t,rfl⟩ := binary (st := t) (by omega)
  exact ⟨a,b,c,t,rfl⟩

set_option maxHeartbeats 4000000 in
theorem aligned (s : State) (i : Input) (ok : Eligible (image s) (frame s)) :
    ∃ cost st, Agree s i cost st := by
  obtain ⟨op,n,supported,hit,args⟩ := ok
  have decode := lookup hit
  simp only [frame,List.length_map] at hit args
  cases supported with
  | add =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(a+b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.add]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_add s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | mul =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨5,(a*b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.mul]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_mul s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | sub =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(a-b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.sub]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_sub s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | div =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨5,(a/b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.div]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_div s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | rem =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨5,(UInt256.mod a b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.rem]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_mod s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | ternary =>
    obtain ⟨a,b,c,t,stack⟩ := ternary args
    refine ⟨8,(UInt256.mulMod a b c) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.ternary]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_mulmod s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | lt =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.lt a b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.lt]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_lt s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | gt =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.gt a b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.gt]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_gt s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | equal =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.eq a b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.equal]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_eq s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | zero =>
    obtain ⟨a,t,stack⟩ := unary args
    refine ⟨3,(UInt256.isZero a) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.zero]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_iszero s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | band =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.land a b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.band]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_and s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | bor =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.lor a b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.bor]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_or s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | bxor =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.xor a b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.bxor]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_xor s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | invert =>
    obtain ⟨a,t,stack⟩ := unary args
    refine ⟨3,(UInt256.lnot a) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.invert]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_not s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | byte =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.byteAt a b) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.byte]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_byte s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | left =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.shiftLeft b a) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.left]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_shl s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | right =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,(UInt256.shiftRight b a) :: t,?_,?_⟩
    · simp only [frame,stack,List.map_cons,Word.right]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_shr s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl

end FormalEVM.Bridge
