import FormalEVM.Proof.Cell.Code
import FormalEVM.EVM.Storage
import FormalEVM.Proof.Library

namespace FormalEVM.Proof.Cell
open EVM

variable (pre : Bytes) (i : Input)

private theorem pushBad (bad result sel : Nat) :
    step (pre ++ finish) i ⟨pre.length,[bad,result,sel],[]⟩ =
      .next 3 ⟨pre.length+2,[39,bad,result,sel],[]⟩ := by
  rw [step]
  dsimp only
  rw [Inline.start,List.drop_length_add_append]
  rfl

theorem badPath (bad result sel : Nat) (branch : bad ≠ 0)
    (target : 39 ∈ jumpdests (pre ++ finish)) :
    Path (pre ++ finish) i ⟨pre.length,[bad,result,sel],[]⟩ 13 ⟨39,[result,sel],[]⟩ := by
  refine Path.first (pushBad pre i bad result sel) (by simp) ?_
  refine Path.first (g := 10) (b := ⟨39,[result,sel],[]⟩) ?_ (by simp) (.refl _)
  rw [step]
  dsimp only
  rw [Inline.fetch]
  change (if bad = 0 then Action.next 10 _ else
    if 39 ∈ jumpdests (pre ++ finish) then Action.next 10 _ else .exception) = _
  rw [ite_eq_right branch,ite_eq_left target]

theorem writePath (result sel : Nat) :
    Path (pre ++ finish) i ⟨pre.length,[0,result,sel],[]⟩ 18
      ⟨pre.length+5,[0,result,result,sel],[]⟩ := by
  refine Path.first (pushBad pre i 0 result sel) (by simp) ?_
  refine Path.first (g := 10) (b := ⟨pre.length+3,[result,sel],[]⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.fetch]; rfl
  refine Path.first (g := 3) (b := ⟨pre.length+4,[result,result,sel],[]⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.fetch]; rfl
  refine Path.first (g := 2) (b := ⟨pre.length+5,[0,result,result,sel],[]⟩)
    ?_ (by simp) (.refl _)
  rw [step]; dsimp only; rw [Inline.fetch]; rfl

theorem store (e : Storage.Env) (s : Storage.State) (result sel : Nat) :
    Storage.step (pre ++ finish) i e ⟨pre.length+5,[0,result,result,sel],[]⟩ s =
      if e.static then .exception else
        .next (Storage.sstoreCost (s.warm 0) (e.original 0) (s.current 0) result) 2301
          ⟨pre.length+6,[result,sel],[]⟩ (s.store e 0 result) := by
  rw [Storage.step,step]; dsimp only; rw [Inline.fetch]; rfl

theorem returnPath (result sel : Nat) :
    Path (pre ++ finish) i ⟨pre.length+6,[result,sel],[]⟩ 13
      ⟨pre.length+11,[0,32,sel],write 32 result⟩ := by
  refine Path.first (g := 2) (b := ⟨pre.length+7,[0,result,sel],[]⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.fetch]; rfl
  refine Path.first (g := 6) (b := ⟨pre.length+8,[sel],write 32 result⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.fetch]
    change Action.next 6 ⟨_,_,put [] 0 (write 32 result)⟩ = _
    have nonempty : write 32 result ≠ [] := by intro h; have len := congrArg List.length h; simp at len
    simp [put,slice,nonempty]
  refine Path.first (g := 3) (b := ⟨pre.length+10,[32,sel],write 32 result⟩) ?_ (by simp) ?_
  · rw [step]; dsimp only; rw [Inline.fetch,Inline.shift]; rfl
  refine Path.first (g := 2) (b := ⟨pre.length+11,[0,32,sel],write 32 result⟩)
    ?_ (by simp) (.refl _)
  rw [step]; dsimp only; rw [Inline.fetch]; rfl

theorem returnHalt (result sel : Nat) :
    step (pre ++ finish) i ⟨pre.length+11,[0,32,sel],write 32 result⟩ =
      .halt 0 false (write 32 result) := by
  rw [step]; dsimp only; rw [Inline.fetch]
  change Action.halt (expand (write 32 result) 0 32) false (slice (write 32 result) 0 32) = _
  simp [expand,slice,List.take_of_length_le]

end FormalEVM.Proof.Cell
