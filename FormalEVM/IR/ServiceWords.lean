import FormalEVM.DSL.Service.Route
import FormalEVM.EVM.Bytes

namespace FormalEVM.IR.ServiceRoute
open EVM DSL.Service

private theorem fold_word (n : Nat) (bs : Bytes) (long : n ≤ bs.length) (a : Nat) :
    ((bs.take n).map UInt8.toNat).foldl (fun acc x => acc * 256 + x) a =
      a * 256^n + read n bs := by
  induction n generalizing a bs with
  | zero => simp [EVM.read]
  | succ n ih =>
    cases bs with
    | nil => simp at long
    | cons b bs =>
      simp only [List.take_succ_cons,List.map_cons,List.foldl_cons,EVM.read,
        List.headD_cons,List.tail_cons]
      rw [ih bs (Nat.le_of_succ_le_succ long),Nat.add_mul,Nat.add_assoc,
        Nat.mul_assoc a,Nat.pow_succ']

/-- The DSL reads only complete words, whereas the EVM pads short reads. -/
theorem word_read {n : Nat} {bs : Bytes} (long : n ≤ bs.length) :
    word ((bs.map UInt8.toNat).take n) = read n bs := by
  rw [word,← List.map_take,fold_word n bs long,Nat.zero_mul,Nat.zero_add]

def values (bs : Bytes) (start count : Nat) : List Nat :=
  (List.range count).map fun j => read 32 (bs.drop (start + 32*j))

@[simp] theorem values_length (bs : Bytes) (start count : Nat) :
    (values bs start count).length = count := by simp [values]

private theorem values_succ (bs : Bytes) (start count : Nat) :
    values bs start (count+1) = read 32 (bs.drop start) :: values bs (start+32) count := by
  unfold values
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Nat.mul_zero,Nat.add_zero,Function.comp_def]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro j _
  rw [show start + 32*j.succ = start + 32 + 32*j by omega]

private theorem option_guard (b : Bool) (n : Nat) (o : Option (List Nat)) (xs : List Nat) :
    (do guard b; return n :: (← o)) = some xs ↔
      b = true ∧ ∃ ys, o = some ys ∧ n :: ys = xs := by
  cases b <;> cases o <;> simp [guard]
  change (none : Option (List Nat)) ≠ some xs
  simp

/-- Characterization at an arbitrary byte offset. It checks every complete
    word against its nominal type and leaves trailing calldata unrestricted. -/
theorem decode_iff {ts : List DSL.Ty} {bs : Bytes} {start : Nat} {xs : List Nat}
    (within : start ≤ bs.length) :
    decode ts ((bs.drop start).map UInt8.toNat) = some xs ↔
      start + 32*ts.length ≤ bs.length ∧
      ((ts.zip (values bs start ts.length)).all fun (t,n) => t.fits n) = true ∧
      xs = values bs start ts.length := by
  induction ts generalizing start xs with
  | nil => simp [decode,values,within,eq_comm]
  | cons t ts ih =>
    rw [decode,option_guard,List.length_cons,values_succ,List.zip_cons_cons,List.all_cons,
      Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,← List.map_drop,List.drop_drop]
    by_cases enough : start + 32 ≤ bs.length
    · have long : 32 ≤ (bs.drop start).length := by simp only [List.length_drop]; omega
      have len : (((bs.drop start).map UInt8.toNat).take 32).length = 32 := by
        rw [List.length_take,List.length_map,Nat.min_eq_left long]
      rw [len,word_read long]
      constructor
      · rintro ⟨⟨_,fit⟩,ys,run,rfl⟩
        obtain ⟨size,fits,rfl⟩ := (ih enough).mp run
        exact ⟨by omega,⟨fit,fits⟩,rfl⟩
      · rintro ⟨size,⟨fit,fits⟩,rfl⟩
        exact ⟨⟨rfl,fit⟩,_,(ih enough).mpr ⟨by omega,fits,rfl⟩,rfl⟩
    · have len : (((bs.drop start).map UInt8.toNat).take 32).length ≠ 32 := by
        rw [List.length_take,List.length_map,List.length_drop]; omega
      have size : ¬start + 32 * (ts.length+1) ≤ bs.length := by omega
      simp only [len,size,false_and]

end FormalEVM.IR.ServiceRoute
