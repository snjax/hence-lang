import FormalEVM.Proof.Account.Code
import FormalEVM.Proof.Account.Receipt
import FormalEVM.Proof.Library
import FormalEVM.Proof.Segments

namespace FormalEVM.Proof.Account
open EVM

variable (pre : Bytes) (i : Input)

theorem checkResult (bad result : Nat) (target : 49 ∈ jumpdests (pre ++ finish false)) :
    Path (pre ++ finish false) i ⟨pre.length,[bad,result],[]⟩ 13
      ⟨if bad = 0 then pre.length+3 else 49,[result],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨pre.length+2,[49,bad,result],[]⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.start,List.drop_length_add_append]; rfl
  refine Path.first (g := 10) (b := ⟨if bad = 0 then pre.length+3 else 49,[result],[]⟩) ?_ (by simp) (.refl _)
  rw [step]; dsimp only; rw [Inline.fetch]
  change (if bad = 0 then Action.next 10 ⟨pre.length+3,[result],[]⟩ else
    if 49 ∈ jumpdests (pre ++ finish false) then .next 10 ⟨49,[result],[]⟩ else .exception) = _
  rw [ite_eq_left target]
  split <;> rfl

theorem writePath (e : Storage.Env) (s : Storage.State) (result : Nat) :
    Storage.Plain (pre ++ finish true) i e ⟨pre.length,[result],[]⟩ s 5
      ⟨pre.length+2,[e.caller,result,result],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨pre.length+1,[result,result],[]⟩) (t := s) ?_ (by simp) ?_
  · rw [Storage.step,step]; dsimp only; rw [Inline.start]; rfl
  refine Storage.first (g := 2) (b := ⟨pre.length+2,[e.caller,result,result],[]⟩)
    (t := s) ?_ (by simp) (.refl _ _)
  rw [Storage.step,step]; dsimp only; rw [Inline.fetch]; rfl

theorem warmStore (s : Storage.State) (e : Storage.Env) (result : Nat) :
    (s.touch e.caller).store e e.caller result = s.store e e.caller result := by
  have warm : (s.touch e.caller).touch e.caller = s.touch e.caller := by
    simp [Storage.State.touch]
  unfold Storage.State.store
  rw [warm]
  rfl

theorem store (e : Storage.Env) (s : Storage.State) (result : Nat) :
    Storage.step (pre ++ finish true) i e ⟨pre.length+2,[e.caller,result,result],[]⟩ s =
      if e.static then .exception else
        .next (Storage.sstoreCost (s.warm e.caller) (e.original e.caller) (s.current e.caller) result) 2301
          ⟨pre.length+3,[result],[]⟩ (s.store e e.caller result) := by
  rw [Storage.step,step]; dsimp only; rw [Inline.fetch]; rfl

theorem returnPath (result : Nat) :
    Path (pre ++ finish true) i ⟨pre.length+3,[result],[]⟩ 13
      ⟨pre.length+8,[0,32],write 32 result⟩ := by
  refine Path.first (g := 2) (b := ⟨pre.length+4,[0,result],[]⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.fetch]; rfl
  refine Path.first (g := 6) (b := ⟨pre.length+5,[],write 32 result⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.fetch]
    change Action.next 6 ⟨_,_,put [] 0 (write 32 result)⟩ = _
    have nonempty : write 32 result ≠ [] := by intro h; have len := congrArg List.length h; simp at len
    simp [put,slice,nonempty]
  refine Path.first (g := 3) (b := ⟨pre.length+7,[32],write 32 result⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.fetch,Inline.shift]; rfl
  refine Path.first (g := 2) (b := ⟨pre.length+8,[0,32],write 32 result⟩)
    ?_ (by simp) (.refl _)
  rw [step]; dsimp only; rw [Inline.fetch]; rfl

theorem returnHalt (result : Nat) :
    step (pre ++ finish true) i ⟨pre.length+8,[0,32],write 32 result⟩ =
      .halt 0 false (write 32 result) := by
  rw [step]; dsimp only; rw [Inline.fetch]
  change Action.halt (expand (write 32 result) 0 32) false (slice (write 32 result) 0 32) = _
  simp [expand,slice,List.take_of_length_le]

theorem stored {pre : Bytes} {i : Input} {s : Storage.State} {e : Storage.Env}
    {prefixCost result : Nat}
    (p : Storage.Plain (pre ++ finish true) i e {} s prefixCost
      ⟨pre.length+2,[e.caller,result,result],[]⟩ (s.touch e.caller)) (gas : Nat) :
    Storage.run (pre ++ finish true) i e gas s = writeResult s e prefixCost result gas := by
  have step := store pre i e (s.touch e.caller) result
  cases ro : e.static
  · let fee := Storage.sstoreCost true (e.original e.caller) (s.current e.caller) result
    rw [ro,ite_eq_right (by decide),warmStore] at step
    rw [show (s.touch e.caller).warm e.caller = true by simp [Storage.State.touch],show (s.touch e.caller).current e.caller = s.current e.caller from rfl] at step
    have positive : 0 < fee := by
      unfold fee Storage.sstoreCost
      rw [ite_eq_left rfl]
      split
      · decide
      split <;> decide
    have tail := Storage.Path.cons step ⟨positive,by simp⟩
      (Storage.Path.ofPure (returnPath pre i result))
    have done := Storage.finish (p.trans tail) (Storage.step_halt (returnHalt pre i result)) gas
    have need : max (max prefixCost (prefixCost + max 2301 (fee + 13)))
        (prefixCost + (fee + 13) + 0) = prefixCost + max 2301 (fee + 13) := by omega
    rw [need] at done
    simpa only [writeResult,ro,Bool.false_or,decide_eq_true_eq,Nat.add_zero,Nat.add_assoc,
      Bool.false_eq_true,↓reduceIte] using done
  · rw [ro,ite_eq_left rfl] at step
    simpa only [writeResult,ro,Bool.true_or,↓reduceIte] using Storage.fail p step gas

end FormalEVM.Proof.Account
