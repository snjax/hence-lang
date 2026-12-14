import MemoryStep

namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

variable {s t : State} {code m : Bytes} {i : Input} {pc fee dest : Nat}
  {k : Scheme code i}
  {stack next : List Nat} {st : Storage.State} {op : UInt8} {arity : Nat}

open Ethereum.EVM (memoryExpansionCost)

def emit (s : State) (item : Ethereum.LogEntry) : State :=
  {s with substate.logSeries := s.substate.logSeries.push item}

theorem emitOutside (s : State) (item : Ethereum.LogEntry) : Outside s (emit s item) := by
  refine ⟨rfl,fun _ _ => rfl,?_,fun _ _ _ => rfl,rfl⟩
  intro a b ha hb
  change s.accountMap.get? _ = _ at hb
  rw [ha] at hb
  rw [Option.some.inj hb]

theorem Mirror.emit (h : Mirror s st) (item : Ethereum.LogEntry) :
    Mirror (Slots.emit s item) {st with logs := st.logs ++ [log item]} := by
  refine ⟨h.existsOwner,h.current,h.accessed,h.refund,?_⟩
  simp only [Slots.emit,h.logs,Array.toList_push,List.map_append,List.map_cons,List.map_nil]

set_option maxHeartbeats 1000000 in
theorem log3 {off n topic x y : Nat} (hit : code[pc]? = some 0xa3)
    (height : stack.length ≤ 1024) (span : off+n ≤ 2^32) (positive : 0 < n)
    (tail : Proves k (pc+1) stack) :
    Proves k pc (off::n::topic::x::y::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨a,u,ha,whereAt,u⟩ := Pure.map_cons ready.stackEq
  obtain ⟨b,v,hb,count,v⟩ := Pure.map_cons u
  obtain ⟨c,w,hc,first,w⟩ := Pure.map_cons v
  obtain ⟨d,r,hd,second,r⟩ := Pure.map_cons w
  obtain ⟨e,t,he,third,rest⟩ := Pure.map_cons r
  rw [hb,hc,hd,he] at ha
  subst off n topic x y
  let item : Ethereum.LogEntry :=
    ⟨s.executionEnv.codeOwner,#[c,d,e],s.machineState.memory.readWithPadding a.toNat b.toNat⟩
  let fee := 375 + 375*3 + 8*b.toNat + expand m a.toNat b.toNat
  let updated := emit s item
  let out := memAdvance updated fee t s.machineState.memory a.toNat b.toNat
  have cost : memoryExpansionCost s .LOG3 = expand m a.toNat b.toNat := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',ha]
    exact expansion ready.active ready.limit (Word.fits _) (Word.fits _)
  have eq : log item =
      ⟨(env s).self,[c.toNat,d.toNat,e.toNat],slice m a.toNat b.toNat⟩ := by
    simp only [log,item,Pure.padded,ready.contents.slices]
    rfl
  have inside : Pure.Untouched updated out := ⟨rfl,rfl,rfl⟩
  have same : Outside s out :=
    (emitOutside s item).trans (h.emit item).existsOwner (.same inside)
  refine ⟨fee,0,(env s).static,pc+1,stack,Storage.extend m a.toNat b.toNat,out,
    {st with logs := st.logs ++ [log item]},by unfold fee; omega,height,?_,?_,
    ⟨ready.installed,ready.args,?_,rest,ready.contents.extend _ _,?_,ready.size,ready.bound,?_⟩,
    Ethereum.Sat256.subNat_toNat _ _,same,(h.emit item).same inside,?_,tail⟩
  · unfold Storage.step step
    rw [hit,eq]
    change (if (env s).static || decide ((c.toNat::d.toNat::e.toNat::stack).length < 3) then
      Storage.Action.exception else _) = _
    have len : ¬(c.toNat::d.toNat::e.toNat::stack).length < 3 := by simp
    simp only [decide_eq_false len,Bool.or_false]
    rfl
  · rw [refStep,Ethereum.EVM.step_log3 s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),ha]
    have len : ¬ (a::b::c::d::e::t).length - 5 + 0 > 1024 := by
      rw [← rest, List.length_map] at height; simp only [List.length_cons]; omega
    have perm : (env s).static = true ↔ ¬s.executionEnv.perm = true := by simp [env]
    have logCost : GasConstants.Glog + GasConstants.Glogdata * b.toNat + 3 * GasConstants.Glogtopic =
        375 + 375*3 + 8*b.toNat := by
      unfold GasConstants.Glog GasConstants.Glogdata GasConstants.Glogtopic; omega
    dsimp only
    rw [cost,ite_eq_right len,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat,
      logCost,Nat.add_comm (expand m a.toNat b.toNat),twoFees]
    simp only [Nat.not_lt_zero,↓reduceIte,perm]
    rfl
  · simp only [out,memAdvance,updated,emit,advance,Word.add,
      show (⟨1⟩ : UInt256).toNat = 1 from rfl,Nat.mod_eq_of_lt (ready.small hit)]
    rw [ready.pos]
  · simp only [out,memAdvance,updated,emit,ready.active]
    rw [UInt256.toNat_ofNat_of_lt (Mbound ready.limit (Word.fits _) (Word.fits _)),
      extendLength positive,Mwords positive]
  · rw [extendLength positive]; exact max_le ready.limit span
  · intro e
    have len := congrArg List.length e
    rw [extendLength positive,List.length_nil] at len
    omega

set_option maxHeartbeats 1000000 in
theorem log2 {off n topic x : Nat} (hit : code[pc]? = some 0xa2)
    (height : stack.length ≤ 1024) (span : off+n ≤ 2^32) (positive : 0 < n)
    (tail : Proves k (pc+1) stack) :
    Proves k pc (off::n::topic::x::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨a,u,ha,whereAt,u⟩ := Pure.map_cons ready.stackEq
  obtain ⟨b,v,hb,count,v⟩ := Pure.map_cons u
  obtain ⟨c,w,hc,first,w⟩ := Pure.map_cons v
  obtain ⟨d,t,hd,second,rest⟩ := Pure.map_cons w
  rw [hb,hc,hd] at ha
  subst off n topic x
  let item : Ethereum.LogEntry :=
    ⟨s.executionEnv.codeOwner,#[c,d],s.machineState.memory.readWithPadding a.toNat b.toNat⟩
  let fee := 375 + 375*2 + 8*b.toNat + expand m a.toNat b.toNat
  let updated := emit s item
  let out := memAdvance updated fee t s.machineState.memory a.toNat b.toNat
  have cost : memoryExpansionCost s .LOG2 = expand m a.toNat b.toNat := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',ha]
    exact expansion ready.active ready.limit (Word.fits _) (Word.fits _)
  have eq : log item =
      ⟨(env s).self,[c.toNat,d.toNat],slice m a.toNat b.toNat⟩ := by
    simp only [log,item,Pure.padded,ready.contents.slices]
    rfl
  have inside : Pure.Untouched updated out := ⟨rfl,rfl,rfl⟩
  have same : Outside s out :=
    (emitOutside s item).trans (h.emit item).existsOwner (.same inside)
  refine ⟨fee,0,(env s).static,pc+1,stack,Storage.extend m a.toNat b.toNat,out,
    {st with logs := st.logs ++ [log item]},by unfold fee; omega,height,?_,?_,
    ⟨ready.installed,ready.args,?_,rest,ready.contents.extend _ _,?_,ready.size,ready.bound,?_⟩,
    Ethereum.Sat256.subNat_toNat _ _,same,(h.emit item).same inside,?_,tail⟩
  · unfold Storage.step step
    rw [hit,eq]
    change (if (env s).static || decide ((c.toNat::d.toNat::stack).length < 2) then
      Storage.Action.exception else _) = _
    have len : ¬(c.toNat::d.toNat::stack).length < 2 := by simp
    simp only [decide_eq_false len,Bool.or_false]
    rfl
  · rw [refStep,Ethereum.EVM.step_log2 s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),ha]
    have len : ¬ (a::b::c::d::t).length - 4 + 0 > 1024 := by
      rw [← rest, List.length_map] at height; simp only [List.length_cons]; omega
    have perm : (env s).static = true ↔ ¬s.executionEnv.perm = true := by simp [env]
    have logCost : GasConstants.Glog + GasConstants.Glogdata * b.toNat + 2 * GasConstants.Glogtopic =
        375 + 375*2 + 8*b.toNat := by
      unfold GasConstants.Glog GasConstants.Glogdata GasConstants.Glogtopic; omega
    dsimp only
    rw [cost,ite_eq_right len,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat,
      logCost,Nat.add_comm (expand m a.toNat b.toNat),twoFees]
    simp only [Nat.not_lt_zero,↓reduceIte,perm]
    rfl
  · simp only [out,memAdvance,updated,emit,advance,Word.add,
      show (⟨1⟩ : UInt256).toNat = 1 from rfl,Nat.mod_eq_of_lt (ready.small hit)]
    rw [ready.pos]
  · simp only [out,memAdvance,updated,emit,ready.active]
    rw [UInt256.toNat_ofNat_of_lt (Mbound ready.limit (Word.fits _) (Word.fits _)),
      extendLength positive,Mwords positive]
  · rw [extendLength positive]; exact max_le ready.limit span
  · intro e
    have len := congrArg List.length e
    rw [extendLength positive,List.length_nil] at len
    omega

end FormalEVM.Bridge.Slots
