import MemoryStep

namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

variable {s t : State} {code m : Bytes} {i : Input} {pc fee dest : Nat}
  {stack next : List Nat} {st : Storage.State} {op : UInt8} {arity : Nat}

open Ethereum.EVM (memoryExpansionCost)

/-- The only hash length used by the token, fixed by the bytecode. -/
def Hash64 : Prop := ∀ b : ByteArray, b.size = 64 →
  (UInt256.ofNat (Ethereum.fromByteArrayBigEndian (Ethereum.KEC b))).toNat = keccak b.data.toList

theorem hash64 (hash : Hash64) (hit : code[pc]? = some 0x20) (height : stack.length+1 ≤ 1024)
    (tail : ∀ n, Complete code i (pc+1) (n::stack)) : Complete code i pc (0::64::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨a,u,ha,whereAt,u⟩ := Pure.map_cons ready.stackEq
  obtain ⟨b,t,hb,count,rest⟩ := Pure.map_cons u
  rw [hb] at ha
  let bytes := s.machineState.memory.readWithPadding a.toNat b.toNat
  let x := UInt256.ofNat (Ethereum.fromByteArrayBigEndian (Ethereum.KEC bytes))
  have data : bytes.data.toList = slice m 0 64 := by
    unfold bytes; rw [Pure.padded,whereAt,count,ready.contents.slices]
  have size : bytes.size = 64 := by rw [← ByteArray.length_toList,data,Pure.slice_length]
  have value : x.toNat = keccak (slice m 0 64) := by rw [←data]; exact hash bytes size
  have cost : memoryExpansionCost s .KECCAK256 = expand m a.toNat b.toNat := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ', ha]
    exact expansion ready.active ready.limit (Word.fits _) (Word.fits _)
  refine memory (off:=0) (n:=64) (raw:=s.machineState.memory) (data:=Storage.extend m 0 64)
    (ts:=x::t) (next:=keccak (slice m 0 64)::stack) (fee:=30+6*words 64+expand m 0 64)
    ready h hit ?_ (by omega) height ?_ (ready.contents.extend _ _) (extendLength (by decide) _)
    (by decide) (by decide) ?_ (tail _)
  · unfold Storage.step step; rw [hit]; rfl
  · simp only [List.map_cons,value,rest]
  · rw [refStep,Ethereum.EVM.step_keccak s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),ha]
    have len : ¬ (a::b::t).length - 2 + 1 > 1024 := by
      rw [← rest,List.length_map] at height; simp only [List.length_cons]; omega
    dsimp only
    rw [cost,ite_eq_right len,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat,
      Nat.add_comm (expand m a.toNat b.toNat),twoFees]
    unfold x bytes
    rw [whereAt,count]
    rfl

theorem viaJump {a : Nat} (eq : a = dest) (hit : code[pc]? = some 0x56)
    (valid : Pure.Destination code dest) (height : stack.length ≤ 1024)
    (tail : Complete code i dest stack) : Complete code i pc (a::stack) := by
  rw [eq]; exact jump hit valid height tail

end FormalEVM.Bridge.Slots
