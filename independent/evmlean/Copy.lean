import Output

namespace FormalEVM.Bridge.Pure
open Ethereum (State UInt256)
open FormalEVM.EVM

/-! The constructors copy the full runtime suffix to empty memory. The copy
    and expansion fees are proved for any positive suffix length. -/

variable {code : Bytes} {i : Input} {pc src n : Nat} {st : List Nat}

/-- This shape does not rely on any padding past the end of the initcode. -/
theorem copied (b : ByteArray) (len : b.size - src = n) (pos : 0 < n) :
    (b.write src .empty 0 n).data.toList = b.data.toList.drop src := by
  have bound : src < b.size := by omega
  simp only [ByteArray.write, Nat.ne_of_gt pos, ↓reduceIte,
    ge_iff_le, Nat.not_le_of_gt bound, len, min_self]
  rw [ByteArray.copySlice_eq_append]
  simp [List.take_of_length_le, len]

open Ethereum.EVM (memoryExpansionCost)

theorem copy (hit : code[pc]? = some 0x39) (height : st.length ≤ 1024)
    (len : code.length - src = n) (pos : 0 < n)
    (tail : Complete code i ⟨pc+1,st,code.drop src⟩) :
    Complete code i ⟨pc,0::src::n::st,[]⟩ := by
  have sliceEq : slice code src n = code.drop src := by
    unfold slice
    rw [List.take_of_length_le (by rw [List.length_drop,len])]
    simp [len]
  apply proceed (fee:=3+3*words n+memCost n) (b:=⟨pc+1,st,code.drop src⟩)
    _ ⟨by omega,height⟩ _ tail
  · unfold step; rw [hit]
    change Action.next (3+3*words n+expand [] 0 n) ⟨pc+1,st,put [] 0 (slice code src n)⟩ = _
    rw [sliceEq]
    have nonempty : (code.drop src).isEmpty = false := by simp; omega
    simp [put,nonempty,slice,expand,pos.ne',show memCost 0 = 0 by decide]
  intro _ _ s ready
  obtain ⟨whereAt,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨a,u,ha,off,u⟩ := map_cons stack
  obtain ⟨b,v,hb,index,v⟩ := map_cons u
  obtain ⟨c,t,hc,count,rest⟩ := map_cons v
  rw [hb,hc] at ha
  obtain ⟨nil,inactive⟩ := blank ready rfl
  have op : (image s)[(frame s).pc]? = some 0x39 := by
    rw [ready.installed,ready.projected]; exact hit
  have small := pcSmall (by rw [ready.installed]; exact ready.size) op
  have bound : words n < UInt256.size := by
    have top : n < UInt256.size := by rw [← count]; exact Word.fits _
    unfold words; omega
  have active : Ethereum.MachineState.M s.machineState.activeWords.toNat a.toNat c.toNat =
      words n := by
    rw [inactive,off,count]
    cases n with
    | zero => contradiction
    | succ k => simp [Ethereum.MachineState.M,words]
  have cost : memoryExpansionCost s .CODECOPY = memCost n := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',ha]
    change Ethereum.EVM.Cₘ (.ofNat (Ethereum.MachineState.M _ a.toNat c.toNat)) - _ = _
    rw [active,inactive]
    change Ethereum.EVM.Cₘ (.ofNat (words n)) - 0 = _
    rw [Nat.sub_zero]
    simp only [Ethereum.EVM.Cₘ,UInt256.toNat_ofNat_of_lt bound,memCost,pow_two]
    rfl
  let out : State := {advance s (3+3*words n+memCost n) t with
    machineState.memory := s.executionEnv.code.write b.toNat s.machineState.memory a.toNat c.toNat
    machineState.activeWords := UInt256.ofNat (words n)}
  refine ⟨out,?_,⟨ready.installed,ready.args,?_,?_,ready.size,ready.bound⟩,
    Ethereum.Sat256.subNat_toNat _ _,rfl,rfl,rfl⟩
  · rw [refStep,Ethereum.EVM.step_codecopy s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ha]
    have limit : ¬ (a::b::c::t).length - 3 + 0 > 1024 := by
      rw [← rest, List.length_map] at height
      simp only [List.length_cons]; omega
    dsimp only
    rw [cost,ite_eq_right limit,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat,
      active]
    have fees : GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32) =
        3+3*words n := by rw [count]; rfl
    rw [fees,Nat.add_comm (memCost n)]
    change (if gas s < memCost n then _ else if gas s - memCost n < 3+3*words n then _ else _) = _
    split_ifs <;> first | rfl | omega
  · have span : s.executionEnv.code.size - src = n := by
      rw [← ByteArray.length_toList]; rw [← ready.installed] at len; exact len
    rw [whereAt] at small
    simp only [frame,out,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt small,whereAt,rest,nil,off,index,count,copied _ span pos]
    rw [← ready.installed]; rfl
  · simp only [out,UInt256.toNat_ofNat_of_lt bound,List.length_drop,len]


end FormalEVM.Bridge.Pure
