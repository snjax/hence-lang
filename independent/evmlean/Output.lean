import Branches

namespace FormalEVM.Bridge.Pure
open Ethereum (State UInt256)
open FormalEVM.EVM

variable {code : Bytes} {i : Input} {pc v n : Nat} {st : List Nat} {m : Bytes}

open Ethereum.EVM (memoryExpansionCost)

theorem blank {s : State} {a : Frame} (h : Ready code i a s)
    (mem : a.memory = []) : s.machineState.memory = .empty ∧
    s.machineState.activeWords = ⟨0⟩ := by
  have eq : s.machineState.memory.data.toList = [] :=
    (congrArg Frame.memory h.projected).trans mem
  have active := h.active
  rw [mem] at active
  exact ⟨ByteArray.eq_of_toList_eq eq, (Word.eq_nat _ _).mpr active⟩

theorem store (hit : code[pc]? = some 0x52) (height : st.length ≤ 1024)
    (tail : Complete code i ⟨pc+1,st,write 32 v⟩) :
    Complete code i ⟨pc,0::v::st,[]⟩ := by
  apply proceed (fee:=6) (b:=⟨pc+1,st,write 32 v⟩) _ ⟨by decide,height⟩ _ tail
  · unfold step; rw [hit]
    change Action.next (3+expand [] 0 32) ⟨pc+1,st,put [] 0 (write 32 v)⟩ = _
    rw [show put [] 0 (write 32 v) = write 32 v from by simp [put,slice]]; rfl
  intro _ _ s ready
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨a,u,ha,off,u⟩ := map_cons stack
  obtain ⟨b,t,hb,val,rest⟩ := map_cons u
  rw [hb] at ha
  obtain ⟨nil,inactive⟩ := blank ready rfl
  have op : (image s)[(frame s).pc]? = some 0x52 := by
    rw [ready.installed,ready.projected]; exact hit
  have small := pcSmall (by rw [ready.installed]; exact ready.size) op
  have cost : memoryExpansionCost s .MSTORE = 3 := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ', ha, inactive]
    change Ethereum.EVM.Cₘ (.ofNat (Ethereum.MachineState.M 0 a.toNat 32)) - _ = _
    rw [off]; rfl
  let out : State := {advance s 6 t with
    machineState.memory := b.toByteArray.write 0 s.machineState.memory a.toNat 32
    machineState.activeWords := UInt256.ofNat
      (Ethereum.MachineState.M s.machineState.activeWords.toNat a.toNat 32)}
  refine ⟨out,?_,⟨ready.installed,ready.args,?_,?_,ready.size,ready.bound⟩,
    Ethereum.Sat256.subNat_toNat _ _,rfl,rfl,rfl⟩
  · rw [refStep,Ethereum.EVM.step_mstore s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ha]
    have len : ¬ (a::b::t).length - 2 + 0 > 1024 := by
      rw [← rest, List.length_map] at height
      simp only [List.length_cons]; omega
    dsimp only
    rw [cost,ite_eq_right len,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat]
    change (if gas s < 3 then _ else if gas s - 3 < 3 then _ else _) = _
    split_ifs <;> first | rfl | omega
  · have len : b.toByteArray.size = 32 := by
      rw [← ByteArray.length_toList,written,write_length]
    rw [pos] at small
    simp only [frame,out,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt small,pos,rest,nil,off,stored b.toByteArray 32 len,written,val]
  · simp only [out,inactive,off,write_length]; rfl

private theorem readAll (bs : Bytes) : slice bs 0 bs.length = bs := by
  simp [slice]

private theorem stopCost {s : State} {a b : UInt256} {t : List UInt256}
    (stack : s.machineState.stack = a::b::t)
    (off : a.toNat = 0) (eq : words b.toNat ≤ s.machineState.activeWords.toNat) :
    memoryExpansionCost s .RETURN = 0 ∧ memoryExpansionCost s .REVERT = 0 := by
  have M : Ethereum.MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat =
      s.machineState.activeWords.toNat := by
    rw [off]
    cases h : b.toNat with
    | zero => rfl
    | succ n =>
      rw [h] at eq
      simpa [Ethereum.MachineState.M,words] using eq
  constructor
  all_goals
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',stack]
    change Ethereum.EVM.Cₘ (.ofNat (Ethereum.MachineState.M _ a.toNat b.toNat)) - _ = _
    rw [M,show UInt256.ofNat s.machineState.activeWords.toNat = s.machineState.activeWords from by
      rw [Word.eq_nat,UInt256.toNat_ofNat_of_lt (Word.fits _)],Nat.sub_self]

theorem terminal {s : State} {fuel : Nat} (r : Bool)
    (hit : code[pc]? = some (if r then 0xfd else 0xf3))
    (ready : Ready code i ⟨pc,0::n::st,m⟩ s)
    (len : n ≤ m.length) (height : st.length ≤ 1024) :
    Matches s (.done r (slice m 0 n) (gas s)) (reference s (fuel+1)) := by
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  obtain ⟨a,u,ha,off,u⟩ := map_cons stack
  obtain ⟨b,t,hb,val,rest⟩ := map_cons u
  rw [hb] at ha
  have cost := stopCost ha off (by
    rw [val,ready.active]
    change words n ≤ words m.length
    unfold words
    omega)
  have short : ¬ (a::b::t).length - 2 + 0 > 1024 := by
    rw [← rest, List.length_map] at height
    simp only [List.length_cons]; omega
  have out : (s.machineState.memory.readWithPadding a.toNat b.toNat).data.toList = slice m 0 n := by
    rw [padded,mem,off,val]
  have op : (image s)[(frame s).pc]? = some (if r then 0xfd else 0xf3) := by
    rw [ready.installed,ready.projected]; exact hit
  unfold reference
  rw [Ethereum.EVM.X]
  cases r
  · rw [Ethereum.EVM.step_return s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ha]
    simp only [cost.1,ite_eq_right short, Nat.not_lt_zero,↓reduceIte, bind,Except.bind]
    exact ⟨_,_,rfl,out,rfl,rfl,rfl,rfl⟩
  · rw [Ethereum.EVM.step_revert s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl),ha]
    simp only [cost.2,ite_eq_right short, Nat.not_lt_zero,↓reduceIte, bind,Except.bind]
    exact ⟨_,_,rfl,out,rfl⟩

theorem halt (r : Bool) (hit : code[pc]? = some (if r then 0xfd else 0xf3))
    (len : m.length = n) (height : st.length ≤ 1024) :
    Complete code i ⟨pc,0::n::st,m⟩ := by
  have edge : step code i ⟨pc,0::n::st,m⟩ = .halt 0 r m := by
    unfold step
    rw [hit,← len]
    have zero : expand m 0 m.length = 0 := by simp [expand]
    cases r <;>
      change Action.halt (expand m 0 m.length) _ (slice m 0 m.length) = _
    all_goals rw [zero,readAll]
  rintro s ready (_|k) (_|fuel) limit budget
  · omega
  · omega
  · omega
  rw [drive,edge]
  dsimp only
  rw [ite_eq_right (Nat.not_lt_zero _),Nat.sub_zero]
  have proof := terminal (fuel:=fuel) r hit ready len.ge height
  rw [← len,readAll] at proof
  exact proof


theorem size (hit : code[pc]? = some 0x59)
    (small : 32*words m.length < modulus)
    (_edge : step code i ⟨pc,st,m⟩ = .next 2 ⟨pc+1,32*words m.length::st,m⟩)
    (height : (32*words m.length::st).length ≤ 1024) :
    Transition code i ⟨pc,st,m⟩ 2 ⟨pc+1,32*words m.length::st,m⟩ := by
  intro s ready
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj ready.projected
  have op : (image s)[(frame s).pc]? = some 0x59 := by
    rw [ready.installed,ready.projected]; exact hit
  have pcBound := pcSmall (by rw [ready.installed]; exact ready.size) op
  apply throughAdvance (st:=(s.machineState.activeWords * (⟨32⟩ : UInt256))::s.machineState.stack)
    ready height pcBound
  · have active : s.machineState.activeWords.toNat = words m.length := ready.active
    simp only [List.map_cons, Word.mul, active, show (⟨32⟩ : UInt256).toNat = 32 from rfl,
      Nat.mul_comm (words m.length),Nat.mod_eq_of_lt small,pos,stack,mem]
  · rw [refStep,Ethereum.EVM.step_msize s (by unfold Ethereum.EVM.decode; rw [lookup op]; rfl)]
    rfl

theorem wordSize (hit : code[pc]? = some 0x59)
    (height : st.length < 1024)
    (tail : Complete code i ⟨pc+1,32::st,write 32 v⟩) :
    Complete code i ⟨pc,st,write 32 v⟩ := by
  apply proceed (fee:=2) (b:=⟨pc+1,32*words (write 32 v).length::st,write 32 v⟩)
    _ ⟨by decide,height⟩ (size hit (by rw [write_length]; decide))
  · rw [write_length]; exact tail
  · unfold step; rw [hit]; rfl

end FormalEVM.Bridge.Pure
