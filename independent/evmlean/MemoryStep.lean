import Memories
import Control

namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

variable {s t : State} {code m : Bytes} {i : Input} {pc fee dest : Nat}
  {k : Scheme code i}
  {stack next : List Nat} {st : Storage.State} {op : UInt8} {arity : Nat}

open Ethereum.EVM (memoryExpansionCost)

variable {off n : Nat} {data : Bytes} {ts : List UInt256} {raw : ByteArray}

def memAdvance (s : State) (fee : Nat) (ts : List UInt256) (raw : ByteArray) (off n : Nat) :=
  {advance s fee ts with
   machineState.memory := raw
   machineState.activeWords :=
     UInt256.ofNat (Ethereum.MachineState.M s.machineState.activeWords.toNat off n)}

theorem memory (ready : Ready code i pc stack m s) (h : Mirror s st) (hit : code[pc]? = some op)
    (edge : Storage.step code i (env s) ⟨pc,stack,m⟩ st = .next fee 0 ⟨pc+1,next,data⟩ st)
    (pos : 0 < fee) (height : next.length ≤ 1024) (args : ts.map UInt256.toNat = next)
    (contents : SameBytes raw.data.toList data)
    (length : data.length = max m.length (off+n))
    (nonempty : 0 < n) (limit : off+n ≤ 2^32)
    (external : refStep s = if gas s < fee then .error .OutOfGass else
      .ok (memAdvance s fee ts raw off n,.none))
    (tail : Proves k (pc+1) next) : Move k.goal s st code i pc stack m := by
  refine ⟨fee,0,false,pc+1,next,data,memAdvance s fee ts raw off n,st,pos,height,edge,?_,
    ⟨ready.installed,ready.args,?_,args,contents,?_,ready.size,ready.bound,?_⟩,
    Ethereum.Sat256.subNat_toNat _ _,.same ⟨rfl,rfl,rfl⟩,h.same ⟨rfl,rfl,rfl⟩,?_,tail⟩
  · simpa only [Bool.false_eq_true,Nat.not_lt_zero,↓reduceIte]
  · simp only [memAdvance,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (ready.small hit)]; rw [ready.pos]
  · have bound : 2^32 < modulus := by decide
    simp only [memAdvance, ready.active]
    rw [UInt256.toNat_ofNat_of_lt
      (Mbound ready.limit (by omega : off < modulus) (by omega : n < modulus)),
      length,Mwords nonempty]
  · rw [length]; exact max_le ready.limit limit
  · intro e; rw [e,List.length_nil] at length; omega

theorem twoFees {α : Type} (r : α) (err : α) (g one two : Nat) :
    (if g < one then err else if g - one < two then err else r) =
      if g < two+one then err else r := by
  split_ifs <;> first | rfl | omega

theorem mstore {value : Nat} (hit : code[pc]? = some 0x52) (height : stack.length ≤ 1024)
    (span : off+32 ≤ 2^32) (tail : Proves k (pc+1) stack) :
    Proves k pc (off::value::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨a,u,ha,whereAt,u⟩ := Pure.map_cons ready.stackEq
  obtain ⟨b,t,hb,val,rest⟩ := Pure.map_cons u
  rw [hb] at ha
  subst off value
  have cost : memoryExpansionCost s .MSTORE = expand m a.toNat 32 := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ', ha]
    exact expansion ready.active ready.limit (Word.fits _) (by decide)
  refine memory (off:=a.toNat) (n:=32) (raw:=b.toByteArray.write 0 s.machineState.memory a.toNat 32)
    (data:=put m a.toNat (write 32 b.toNat)) (fee:=3+expand m a.toNat 32)
    ready h hit ?_ (by omega) height rest ?_ ?_ (by decide) span ?_ tail
  · unfold Storage.step step; rw [hit]; rfl
  · have sz : b.toByteArray.size - 0 = 32 := by
      rw [Nat.sub_zero,←ByteArray.length_toList,Pure.written,write_length]
    rw [writeBytes _ _ _ sz (by decide),List.drop_zero,Pure.written]
    exact ready.contents.put _ _
  · rw [putLength (by rw [write_length]; decide),write_length]
  · rw [refStep,Ethereum.EVM.step_mstore s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),ha]
    have len : ¬ (a::b::t).length - 2 + 0 > 1024 := by
      rw [← rest, List.length_map] at height; simp only [List.length_cons]; omega
    dsimp only
    rw [cost,ite_eq_right len,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat,
      Nat.add_comm (expand m a.toNat 32),twoFees]
    rfl

theorem codecopy {src : Nat} (hit : code[pc]? = some 0x39) (height : stack.length ≤ 1024)
    (size : code.length-src = n) (positive : 0 < n) (span : off+n ≤ 2^32)
    (tail : Proves k (pc+1) stack) : Proves k pc (off::src::n::stack) := by
  apply proceed
  intro m s st ready h
  obtain ⟨a,u,ha,whereAt,u⟩ := Pure.map_cons ready.stackEq
  obtain ⟨b,v,hb,index,v⟩ := Pure.map_cons u
  obtain ⟨c,t,hc,count,rest⟩ := Pure.map_cons v
  rw [hb,hc] at ha
  subst off src n
  have cost : memoryExpansionCost s .CODECOPY = expand m a.toNat c.toNat := by
    unfold memoryExpansionCost
    simp only [memoryExpansionCost.μᵢ',ha]
    exact expansion ready.active ready.limit (Word.fits _) (Word.fits _)
  refine memory (off:=a.toNat) (n:=c.toNat) (raw:=s.executionEnv.code.write b.toNat
    s.machineState.memory a.toNat c.toNat) (data:=put m a.toNat (slice code b.toNat c.toNat))
    (fee:=3+3*words c.toNat+expand m a.toNat c.toNat)
    ready h hit ?_ (by omega) height rest ?_ ?_ positive span ?_ tail
  · unfold Storage.step step; rw [hit]; rfl
  · have sz : s.executionEnv.code.size - b.toNat = c.toNat := by
      rw [←ByteArray.length_toList]; rw [←ready.installed] at size; exact size
    have source : s.executionEnv.code.data.toList.drop b.toNat = slice code b.toNat c.toNat := by
      rw [show s.executionEnv.code.data.toList = code from ready.installed]
      unfold slice
      rw [List.take_of_length_le (by rw [List.length_drop,size])]
      simp [size]
    rw [writeBytes _ _ _ sz positive, source]
    exact ready.contents.put _ _
  · rw [putLength (by rw [Pure.slice_length]; exact positive),Pure.slice_length]
  · rw [refStep,Ethereum.EVM.step_codecopy s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),ha]
    have len : ¬ (a::b::c::t).length - 3 + 0 > 1024 := by
      rw [← rest,List.length_map] at height; simp only [List.length_cons]; omega
    dsimp only
    rw [cost,ite_eq_right len,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_subNat,
      Nat.add_comm (expand m a.toNat c.toNat),twoFees]
    rfl

theorem msize (hit : code[pc]? = some 0x59) (height : stack.length+1 ≤ 1024)
    (tail : ∀ n, Proves k (pc+1) (n::stack)) : Proves k pc stack := by
  apply proceed
  intro m s st ready h
  let x := s.machineState.activeWords * (⟨32⟩ : UInt256)
  let t := advance s 2 (x::s.machineState.stack)
  refine pass (t:=t) ready h (fee:=2) (next:=32*words m.length::stack) ?_ (by decide) height
    ?_ ?_ ?_ rfl rfl (Ethereum.Sat256.subNat_toNat _ _) ⟨rfl,rfl,rfl⟩ (tail _)
  · unfold Storage.step step; rw [hit]; rfl
  · rw [refStep,Ethereum.EVM.step_msize s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl)]
    have len : ¬s.machineState.stack.length - 0 + 1 > 1024 := by
      rw [← ready.stackEq,List.length_map] at height; omega
    rw [ite_eq_right len]; rfl
  · simp only [t,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (ready.small hit)]; rw [ready.pos]
  · have limit := ready.limit
    have fit : 32*words m.length < modulus := by unfold words modulus; omega
    simp only [t,advance,List.map_cons,x,Word.mul,ready.active,show (⟨32⟩ : UInt256).toNat = 32 from rfl,
      Nat.mul_comm (words m.length),Nat.mod_eq_of_lt fit,ready.stackEq]

end FormalEVM.Bridge.Slots
