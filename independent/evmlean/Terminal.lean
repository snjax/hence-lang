import Memories

namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

variable {s t : State} {code m : Bytes} {i : Input} {pc fee dest : Nat}
  {stack next : List Nat} {st : Storage.State} {op : UInt8} {arity : Nat}

open Ethereum.EVM (memoryExpansionCost)

theorem halt {off n : Nat} (r : Bool) (hit : code[pc]? = some (if r then 0xfd else 0xf3))
    (height : stack.length ≤ 1024) : Complete code i pc (off::n::stack) := by
  rintro m s st entry ready h (_|k) (_|fuel) limit budget
  · omega
  · omega
  · omega
  obtain ⟨a,u,ha,whereAt,u⟩ := Pure.map_cons ready.stackEq
  obtain ⟨b,t,hb,val,rest⟩ := Pure.map_cons u
  rw [hb] at ha
  subst off n
  have edge : Storage.step code i (env s) ⟨pc,a.toNat::b.toNat::stack,m⟩ st =
      .halt (expand m a.toNat b.toNat) r (slice m a.toNat b.toNat) := by
    unfold Storage.step step
    rw [hit]
    cases r <;> rfl
  have cost : memoryExpansionCost s (if r then .REVERT else .RETURN) = expand m a.toNat b.toNat := by
    cases r <;> unfold memoryExpansionCost <;>
      simp only [memoryExpansionCost.μᵢ',ha, Bool.false_eq_true, ↓reduceIte]
    all_goals exact expansion ready.active ready.limit (Word.fits _) (Word.fits _)
  have len : ¬ (a::b::t).length - 2 + 0 > 1024 := by
    rw [← rest, List.length_map] at height; simp only [List.length_cons]; omega
  have out : (s.machineState.memory.readWithPadding a.toNat b.toNat).data.toList =
      slice m a.toNat b.toNat := (Pure.padded _ _ _).trans (ready.contents.slices _ _)
  rw [Storage.drive,edge]
  dsimp only
  unfold reference
  rw [Ethereum.EVM.X]
  cases r
  · change memoryExpansionCost s .RETURN = _ at cost
    rw [Ethereum.EVM.step_return s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),ha]
    simp only [cost,ite_eq_right len,Bool.false_eq_true,↓reduceIte]
    by_cases low : gas s < expand m a.toNat b.toNat
    · unfold gas at *
      simp only [ite_eq_left low,bind,Except.bind]
      exact ⟨rfl,Or.inl rfl⟩
    unfold gas at *
    simp only [ite_eq_right low,bind,Except.bind]
    refine ⟨_,_,rfl,out,?_,.same ⟨rfl,rfl,rfl⟩,h.same ⟨rfl,rfl,rfl⟩⟩
    exact Ethereum.Sat256.subNat_toNat _ _
  · change memoryExpansionCost s .REVERT = _ at cost
    rw [Ethereum.EVM.step_revert s (by unfold Ethereum.EVM.decode; rw [lookup (ready.hit hit)]; rfl),ha]
    simp only [cost,ite_eq_right len,↓reduceIte]
    by_cases low : gas s < expand m a.toNat b.toNat
    · unfold gas at *
      simp only [ite_eq_left low,bind,Except.bind]
      exact ⟨rfl,Or.inl rfl⟩
    unfold gas at *
    simp only [ite_eq_right low,bind,Except.bind]
    exact ⟨rfl,_,_,rfl,out,Ethereum.Sat256.subNat_toNat _ _⟩

end FormalEVM.Bridge.Slots
