import FormalEVM.World.WireCall
import FormalEVM.Proof.Binary
import FormalEVM.Proof.MemOps

namespace FormalEVM.EVM

private theorem injective {n : Nat} {xs ys : Bytes}
    (lx : xs.length = n) (ly : ys.length = n) (h : read n xs = read n ys) :
    xs = ys := by
  induction n generalizing xs ys with
  | zero => simp_all
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [read,List.headD_cons,List.tail_cons] at h
        have top := congrArg (· / 256^n) h
        have pos : 0 < 256^n := Nat.pow_pos (by decide)
        rw [Nat.mul_comm x.toNat,Nat.mul_comm y.toNat,Nat.mul_add_div pos,
          Nat.mul_add_div pos,Nat.div_eq_of_lt (read_lt ..),Nat.div_eq_of_lt (read_lt ..)] at top
        have e : x = y := UInt8.toNat_inj.mp (by simpa using top)
        rw [e] at h
        rw [e,ih (Nat.succ.inj lx) (Nat.succ.inj ly) (Nat.add_left_cancel h)]

/-- Canonical re-encoding of every complete byte prefix, with arbitrary suffix. -/
theorem writeRead {n : Nat} {d : Bytes} (fits : n ≤ d.length) :
    write n (read n d) = d.take n := by
  apply injective (write_length ..) (by simp [fits])
  rw [read_write,Nat.mod_eq_of_lt (read_lt ..)]
  clear fits
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    cases d with
    | nil => rfl
    | cons x xs =>
      simp only [List.take_succ_cons,read,List.headD_cons,List.tail_cons]
      rw [← ih]

end FormalEVM.EVM

namespace FormalEVM.Proof
open EVM

theorem calldata_words (i : Input) (long : 68 ≤ i.data.length) :
    write 4 (read 4 i.data) ++ (write 32 (x i) ++ write 32 (y i)) = slice i.data 0 68 := by
  unfold x y
  rw [writeRead (by omega : 4 ≤ i.data.length),
    writeRead (by rw [List.length_drop]; omega : 32 ≤ (i.data.drop 4).length),
    writeRead (by rw [List.length_drop]; omega : 32 ≤ (i.data.drop 36).length),
    sliceTaken (by omega),List.drop_zero]
  have pair (m n : Nat) (d : Bytes) : d.take m ++ (d.drop m).take n = d.take (m+n) := by
    rw [← List.take_append_drop m (d.take (m+n)),List.take_take,List.drop_take,
      Nat.min_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  rw [← List.append_assoc,pair 4 32,pair 36 32]

end FormalEVM.Proof
