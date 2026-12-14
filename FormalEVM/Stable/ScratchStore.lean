import FormalEVM.Stable.Scratch

namespace FormalEVM.Stable
open EVM

private theorem scratch_take (xs : List Nat) (k : Nat) :
    (scratch xs).take (k*32) = scratch (xs.take k) := by
  induction xs generalizing k with
  | nil => simp [scratch]
  | cons y ys ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (write 32 y ++ scratch ys).take ((k+1)*32) = write 32 y ++ scratch (ys.take k)
      have h := List.take_length_add_append (l₁ := write 32 y) (l₂ := scratch ys) (k*32)
      rw [write_length,ih] at h
      rwa [Nat.succ_mul,Nat.add_comm]

private theorem scratch_drop (xs : List Nat) (k : Nat) :
    (scratch xs).drop (k*32) = scratch (xs.drop k) := by
  induction xs generalizing k with
  | nil => simp [scratch]
  | cons y ys ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (write 32 y ++ scratch ys).drop ((k+1)*32) = scratch (ys.drop k)
      have h := List.drop_length_add_append (l₁ := write 32 y) (l₂ := scratch ys) (k*32)
      rw [write_length,ih] at h
      rwa [Nat.succ_mul,Nat.add_comm]

private theorem scratch_zero (n : Nat) :
    List.replicate (n*32) (0 : UInt8) = scratch (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,List.replicate_succ]
    change (write 32 0 ++ List.replicate (n*32) (0 : UInt8)) = write 32 0 ++ scratch (List.replicate n 0)
    rw [ih]

theorem scratch_write (xs : List Nat) (k x : Nat) :
    put (scratch xs) (k*32) (write 32 x) =
    scratch (xs.take k ++ List.replicate (k-xs.length) 0 ++ [x] ++ xs.drop (k+1)) := by
  rw [put,show (write 32 x).isEmpty = false from rfl,ite_eq_right (by decide),write_length,
      ←Nat.succ_mul,scratch_drop,slice,List.drop_zero,scratch_take,scratch_size,List.length_take,
      show k*32-min k xs.length*32 = (k-xs.length)*32 by omega,scratch_zero]
  simp only [scratch,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- A store within a known memory prefix preserves arbitrary following words. -/
theorem scratch_replace (xs : List Nat) (k x : Nat) (fits : k < xs.length) :
    put (scratch xs) (k*32) (write 32 x) =
    scratch (xs.take k ++ [x] ++ xs.drop (k+1)) := by
  rw [scratch_write, Nat.sub_eq_zero_of_le (Nat.le_of_lt fits), List.replicate_zero,
    List.append_nil]

end FormalEVM.Stable
