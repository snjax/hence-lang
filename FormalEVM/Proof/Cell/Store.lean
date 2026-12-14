import FormalEVM.Proof.Cell.Suffix
import FormalEVM.Proof.Segments

namespace FormalEVM.Proof.Cell
open EVM

/-- A preceding SLOAD has warmed slot zero. The 2301 stipend guard
    restricts admission and is never charged as a fee. -/
def writeResult (s : Storage.State) (e : Storage.Env) (prefixCost result gas : Nat) :
    Storage.Outcome :=
  let fee := Storage.sstoreCost true (e.original 0) (s.current 0) result
  if e.static || decide (gas < prefixCost + max 2301 (fee + 13)) then (.exception,s)
  else (.done false (write 32 result) (gas - (prefixCost + fee + 13)),s.store e 0 result)

private theorem warmStore (s : Storage.State) (e : Storage.Env) (result : Nat) :
    (s.touch 0).store e 0 result = s.store e 0 result := by
  have warm : (s.touch 0).touch 0 = s.touch 0 := by
    simp [Storage.State.touch]
  unfold Storage.State.store
  rw [warm]
  rfl

theorem stored {pre : Bytes} {i : Input} {s : Storage.State} {e : Storage.Env}
    {prefixCost result sel : Nat}
    (p : Storage.Plain (pre ++ finish) i e {} s prefixCost
      ⟨pre.length+5,[0,result,result,sel],[]⟩ (s.touch 0)) (gas : Nat) :
    Storage.run (pre ++ finish) i e gas s = writeResult s e prefixCost result gas := by
  have step := store pre i e (s.touch 0) result sel
  cases ro : e.static
  · let fee := Storage.sstoreCost true (e.original 0) (s.current 0) result
    rw [ro,ite_eq_right (by decide),warmStore] at step
    rw [show (s.touch 0).warm 0 = true from rfl,show (s.touch 0).current 0 = s.current 0 from rfl] at step
    have positive : 0 < fee := by
      unfold fee Storage.sstoreCost
      rw [ite_eq_left rfl]
      split
      · decide
      split <;> decide
    have tail := Storage.Path.cons step ⟨positive,by simp⟩
      (Storage.Path.ofPure (returnPath pre i result sel))
    have done := Storage.finish (p.trans tail) (Storage.step_halt (returnHalt pre i result sel)) gas
    have need : max (max prefixCost (prefixCost + max 2301 (fee + 13)))
        (prefixCost + (fee + 13) + 0) = prefixCost + max 2301 (fee + 13) := by omega
    rw [need] at done
    simpa only [writeResult,ro,Bool.false_or,decide_eq_true_eq,Nat.add_zero,Nat.add_assoc,
      Bool.false_eq_true,↓reduceIte] using done
  · rw [ro,ite_eq_left rfl] at step
    simpa only [writeResult,ro,Bool.true_or,↓reduceIte] using Storage.fail p step gas

end FormalEVM.Proof.Cell
