import Frame
import Ethereum.Theory.OpcodeLemmas

namespace FormalEVM.Bridge
open Ethereum (State UInt256)
open FormalEVM.EVM

/-- Opcode and number of required stack words. -/
inductive Supported : UInt8 → Nat → Prop where
  | add : Supported 0x01 2
  | mul : Supported 0x02 2
  | sub : Supported 0x03 2
  | div : Supported 0x04 2
  | rem : Supported 0x06 2
  | ternary : Supported 0x09 3
  | lt : Supported 0x10 2
  | gt : Supported 0x11 2
  | equal : Supported 0x14 2
  | zero : Supported 0x15 1
  | band : Supported 0x16 2
  | bor : Supported 0x17 2
  | bxor : Supported 0x18 2
  | invert : Supported 0x19 1
  | byte : Supported 0x1a 2
  | left : Supported 0x1b 2
  | right : Supported 0x1c 2
  | pop : Supported 0x50 1
  | jumpdest : Supported 0x5b 0
  | push0 : Supported 0x5f 0
  | dup1 : Supported 0x80 1
  | dup2 : Supported 0x81 2
  | dup3 : Supported 0x82 3
  | dup4 : Supported 0x83 4
  | dup5 : Supported 0x84 5
  | dup6 : Supported 0x85 6
  | dup10 : Supported 0x89 10
  | swap1 : Supported 0x90 2
  | swap2 : Supported 0x91 3
  | swap3 : Supported 0x92 4

/-- Side conditions about local data only. The operand values are unrestricted. -/
def Eligible (code : Bytes) (f : Frame) : Prop :=
  ∃ op n, Supported op n ∧ code[f.pc]? = some op ∧ n ≤ f.stack.length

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

private theorem words4 {st : List UInt256} (h : 4 ≤ st.length) :
    ∃ a b c d t, st = a::b::c::d::t := by
  obtain ⟨a,t,rfl⟩ := unary (st := st) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨b,c,d,t,rfl⟩ := ternary (st := t) (by omega)
  exact ⟨a,b,c,d,t,rfl⟩

private theorem words5 {st : List UInt256} (h : 5 ≤ st.length) :
    ∃ a b c d e t, st = a::b::c::d::e::t := by
  obtain ⟨a,t,rfl⟩ := unary (st := st) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨b,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨c,d,e,t,rfl⟩ := ternary (st := t) (by omega)
  exact ⟨a,b,c,d,e,t,rfl⟩

private theorem words6 {st : List UInt256} (h : 6 ≤ st.length) :
    ∃ a b c d e f t, st = a::b::c::d::e::f::t := by
  obtain ⟨a,t,rfl⟩ := unary (st := st) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨b,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨c,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨d,e,f,t,rfl⟩ := ternary (st := t) (by omega)
  exact ⟨a,b,c,d,e,f,t,rfl⟩

private theorem words10 {st : List UInt256} (h : 10 ≤ st.length) :
    ∃ a b c d e f g hh ii j t, st = a::b::c::d::e::f::g::hh::ii::j::t := by
  obtain ⟨a,t,rfl⟩ := unary (st := st) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨b,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨c,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨d,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨e,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨f,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨g,t,rfl⟩ := unary (st := t) (by omega)
  simp only [List.length_cons] at h
  obtain ⟨hh,ii,j,t,rfl⟩ := ternary (st := t) (by omega)
  exact ⟨a,b,c,d,e,f,g,hh,ii,j,t,rfl⟩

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
  | pop =>
    obtain ⟨a,t,stack⟩ := unary args
    refine ⟨2,t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_pop s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | jumpdest =>
    refine ⟨1,s.machineState.stack,?_,?_⟩
    · simp only [frame]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_jumpdest s (by unfold Ethereum.EVM.decode; rw [decode]; rfl)]
      rfl
  | push0 =>
    refine ⟨2,⟨0⟩::s.machineState.stack,?_,?_⟩
    · simp only [frame]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_push0 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl)]
      rfl
  | dup1 =>
    obtain ⟨a,t,stack⟩ := unary args
    refine ⟨3,a::a::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_dup1 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | dup2 =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,b::a::b::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_dup2 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | dup3 =>
    obtain ⟨a,b,c,t,stack⟩ := ternary args
    refine ⟨3,c::a::b::c::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_dup3 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | dup4 =>
    obtain ⟨a,b,c,d,t,stack⟩ := words4 args
    refine ⟨3,d::a::b::c::d::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_dup4 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | dup5 =>
    obtain ⟨a,b,c,d,e,t,stack⟩ := words5 args
    refine ⟨3,e::a::b::c::d::e::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_dup5 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | dup6 =>
    obtain ⟨a,b,c,d,e,f,t,stack⟩ := words6 args
    refine ⟨3,f::a::b::c::d::e::f::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_dup6 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | dup10 =>
    obtain ⟨a,b,c,d,e,f,g,hh,ii,j,t,stack⟩ := words10 args
    refine ⟨3,j::a::b::c::d::e::f::g::hh::ii::j::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_dup10 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | swap1 =>
    obtain ⟨a,b,t,stack⟩ := binary args
    refine ⟨3,b::a::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_swap1 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | swap2 =>
    obtain ⟨a,b,c,t,stack⟩ := ternary args
    refine ⟨3,c::b::a::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_swap2 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl
  | swap3 =>
    obtain ⟨a,b,c,d,t,stack⟩ := words4 args
    refine ⟨3,d::b::c::a::t,?_,?_⟩
    · simp only [frame,stack,List.map_cons]
      unfold step
      rw [hit]
      rfl
    · rw [refStep, Ethereum.EVM.step_swap3 s (by unfold Ethereum.EVM.decode; rw [decode]; rfl), stack]
      rfl

end FormalEVM.Bridge
