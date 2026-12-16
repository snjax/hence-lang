import FormalEVM.IR.Auto.Batch.Distinct
import FormalEVM.IR.Auto.Batch.Source

/-! A constructor comparison can read msg.sender or any validated ABI word.
Both operands use the same source language as the following assignments.
The first failed comparison jumps to the shared empty revert before SSTORE. -/
namespace FormalEVM.IR.Auto.Batch.Pairwise
open EVM Region

abbrev Pairs := List (Source × Source)

def guards (c : Bytes) (offset arity : Nat) : Pairs → Nat → Bool
  | [], _ => true
  | (a,b) :: rest, pc =>
    a.checked c pc offset arity && b.checked c (a.endPC pc) offset arity &&
    site c (b.endPC (a.endPC pc)) Distinct.rejectEqual &&
    guards c offset arity rest (b.endPC (a.endPC pc) + 4)

def after : Pairs → Nat → Nat
  | [], pc => pc
  | (a,b) :: rest, pc => after rest (b.endPC (a.endPC pc) + 4)

def clean (pairs : Pairs) (sender : Nat) (args : List Nat) : Bool :=
  pairs.all fun (a,b) => a.value sender args != b.value sender args

def checks (sender : Nat) (args : List Nat) : Pairs → Nat
  | [] => 0
  | (a,b) :: rest =>
    let fee := a.fee + b.fee + 16
    if a.value sender args = b.value sender args then fee else fee + checks sender args rest

theorem screen {c rt : Bytes} {pc n : Nat} {i : Input} {pairs : Pairs}
    {sender addr : Nat} {s : Storage.State} (data : Bytes)
    (ok : guards c rt.length n pairs pc = true)
    (dest : denial ∈ jumpdests (c ++ data)) (len : data.length = 32*n) :
    Storage.Plain (c ++ data) i {caller := sender,self := addr} ⟨pc,[],rt ++ data⟩ s
      (checks sender (decode n data) pairs)
      ⟨if clean pairs sender (decode n data) then after pairs pc else denial,[],rt ++ data⟩ s := by
  induction pairs generalizing pc with
  | nil => exact .refl _ _
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    simp only [guards,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨left,right⟩,test⟩,tail⟩ := ok
    have first := Source.push (sender := sender) (addr := addr) (s := s) (i := i) left len
    have both := Storage.join first (Source.pushOn _ (by simp) right len)
    have path := Storage.join both (Storage.Path.ofPure (Distinct.rejectEqualAt (site.append test data) dest))
    by_cases bad : a.value sender (decode n data) = b.value sender (decode n data)
    · rw [ite_eq_left bad.symm] at path
      simpa [checks,clean,bad] using path
    · rw [ite_eq_right (Ne.symm bad)] at path
      simp only [checks,clean,List.all_cons,Bool.and_eq_true,bne_iff_ne,ne_eq,bad,not_false_eq_true,true_and,↓reduceIte,after]
      exact Storage.join path (ih tail)

end FormalEVM.IR.Auto.Batch.Pairwise
