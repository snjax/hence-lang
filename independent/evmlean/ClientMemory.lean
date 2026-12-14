import Inputs
import FormalEVM.Proof.MemOps
import Output
import StaticMemory

namespace FormalEVM.Bridge.Pure.Client
open Ethereum (State UInt256)
open FormalEVM.EVM FormalEVM.Proof
open FormalEVM.World (Address)
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

open Ethereum.EVM (memoryExpansionCost)

private theorem copied (b : ByteArray) (size : 68 ≤ b.size) :
    (b.write 0 .empty 0 68).data.toList = LibraryCall.mem b.data.toList := by
  have cut : 0 + 68 ≤ b.data.toList.length := by rwa [ByteArray.length_toList]
  rw [LibraryCall.mem_eq,LibraryCall.args,sliceTaken cut, List.drop_zero]
  have pos : ¬ 0 ≥ b.size := by omega
  simp only [ByteArray.write, show ¬ (68:Nat) = 0 by decide, pos, ↓reduceIte,
    Nat.sub_zero, Nat.min_eq_left size]
  rw [ByteArray.copySlice_eq_append]
  simp [Nat.sub_eq_zero_of_le size]

variable {code : Bytes} {i : Input} {pc : Nat} {st : List Nat} {m : Bytes}

theorem copy (hit : code[pc]? = some 0x37) (size : 68 ≤ i.data.length) :
    Transition code i ⟨pc,[0,0,68],[]⟩ 21 ⟨pc+1,[],LibraryCall.mem i.data⟩ := by
  intro s ready
  obtain ⟨whereAt,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨a,u,ha,off,u⟩ := map_cons stack
  obtain ⟨b,v,hb,index,v⟩ := map_cons u
  obtain ⟨c,t,hc,count,rest⟩ := map_cons v
  rw [hb,hc] at ha
  obtain ⟨nil,inactive⟩ := blank ready rfl
  have op : (image s)[(frame s).pc]? = some 0x37 := by
    rw [ready.installed,ready.projected]; exact hit
  have small := pcSmall (by rw [ready.installed]; exact ready.size) op
  have active : Ethereum.MachineState.M s.machineState.activeWords.toNat a.toNat c.toNat =
      3 := by rw [inactive,off,count]; rfl
  have cost : memoryExpansionCost s .CALLDATACOPY = 9 := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',ha]
    change Ethereum.EVM.Cₘ (.ofNat (Ethereum.MachineState.M _ a.toNat c.toNat)) - _ = _
    rw [active,inactive]
    rfl
  let out : State := {advance s 21 t with
    machineState.memory := s.executionEnv.calldata.write b.toNat s.machineState.memory a.toNat c.toNat
    machineState.activeWords := UInt256.ofNat 3}
  refine ⟨out,?_,⟨ready.installed,ready.args,?_,?_,ready.size,ready.bound⟩,
    Ethereum.Sat256.subNat_toNat _ _,rfl,rfl,rfl⟩
  · rw [refStep,Ethereum.EVM.step_calldatacopy s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ha]
    have limit : ¬ (a::b::c::t).length - 3 + 0 > 1024 := by
      have height : ([] : List Nat).length ≤ 1024 := by decide
      rw [← rest, List.length_map] at height
      simp only [List.length_cons]; omega
    dsimp only
    rw [cost,ite_eq_right limit,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat,active]
    have fees : GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32) =
        12 := by rw [count]; rfl
    rw [fees]
    change (if gas s < 9 then _ else if gas s - 9 < 12 then _ else _) = _
    split_ifs <;> first | rfl | omega
  · have enough : 68 ≤ s.executionEnv.calldata.size := by
      rw [← ByteArray.length_toList]; rw [← ready.args] at size; exact size
    rw [whereAt] at small
    simp only [frame,out,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt small,whereAt,rest,nil,off,index,count,copied _ enough]
    rw [← ready.args]; rfl
  · simp only [out,LibraryCall.mem_length]; rfl

theorem request {s : State} (hit : code[pc]? = some 0x5a) (height : st.length < 1024)
    (ready : Ready code i ⟨pc,st,m⟩ s) :
    ∃ t, refStep s = (if gas s < 2 then .error .OutOfGass else .ok (t,.none)) ∧
      Ready code i ⟨pc+1,(gas s-2)::st,m⟩ t ∧ gas t = gas s - 2 ∧ Untouched s t := by
  obtain ⟨whereAt,stack,mem⟩ := Frame.mk.inj ready.projected
  have op : (image s)[(frame s).pc]? = some 0x5a := by
    rw [ready.installed,ready.projected]; exact hit
  have small := pcSmall (by rw [ready.installed]; exact ready.size) op
  apply throughAdvance (b:=⟨pc+1,(gas s-2)::st,m⟩) (fee:=2)
    (st:=(s.machineState.gasAvailable.subNat 2).toUInt256::s.machineState.stack)
    ready (by exact height) small
  · simp only [whereAt,List.map_cons,stack,mem]
    have eq := Ethereum.Sat256.subNat_toNat s.machineState.gasAvailable 2
    exact congrArg (fun g => Frame.mk (pc+1) (g::st) m) eq.symm
  · rw [refStep,Ethereum.EVM.step_gas s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl)]
    simp only [Nat.sub_zero,List.length_cons]
    rfl

end FormalEVM.Bridge.Pure.Client
