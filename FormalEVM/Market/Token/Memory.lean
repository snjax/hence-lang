import FormalEVM.World.Transfer

namespace FormalEVM.Market.Token.Memory
open EVM

/-- Intermediate buffer after writing only the selector. The previous
    contents may contain arbitrary return data from another contract. -/
def header (id : Nat) (m : Bytes) :=
  write 4 id ++ (List.replicate 28 0 ++ m.drop 32)

def gap (m : Bytes) (n : Nat) := slice (List.replicate 28 0 ++ m.drop 32) 0 n

theorem header_ok {m : Bytes} (id : Nat)
    (selector : write 32 (id <<< 224) = write 4 id ++ List.replicate 28 0) :
    put m 0 (write 32 (id <<< 224)) = header id m := by
  rw [put,show (write 32 (id <<< 224)).isEmpty = false by rfl,ite_eq_right (by decide),
    write_length,selector]
  simp [header,slice]

@[simp] theorem gap_length (m : Bytes) (n : Nat) : (gap m n).length = n := by
  simp [gap,slice]
  omega

theorem header_length {m : Bytes} (id : Nat) (len : m.length = 64) :
    (header id m).length = 64 := by simp [header,len]

private theorem keep (a b : Bytes) (n : Nat) :
    slice (a ++ b) 0 (a.length + n) = a ++ slice b 0 n := by
  simp only [slice,List.drop_zero,List.take_append,List.take_of_length_le (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.length_append,Nat.add_sub_add_left,List.append_assoc]

theorem amount {m : Bytes} {n : Nat} (len : m.length = 64) (bound : 28 ≤ n) (id x : Nat) :
    put (header id m) (4+n) (write 32 x) =
      write 4 id ++ (gap m n ++ write 32 x) := by
  have endPos : (header id m).length ≤ 4+n+32 := by rw [header_length id len]; omega
  rw [put,show (write 32 x).isEmpty = false by rfl,ite_eq_right (by decide),
    write_length,List.drop_eq_nil_of_le endPos,List.append_nil]
  unfold header
  rw [show 4+n = (write 4 id).length+n by simp,keep,List.append_assoc]
  rfl

theorem field {a b c : Bytes} {n : Nat} (left : a.length = n) (row : 32 ≤ b.length) (x : Nat) :
    put (a ++ (b ++ c)) n (write 32 x) =
      a ++ (write 32 x ++ (b.drop 32 ++ c)) := by
  subst n
  rw [put,show (write 32 x).isEmpty = false by rfl,ite_eq_right (by decide),write_length,
    ← List.drop_drop,List.drop_left,List.drop_append_of_le_length row]
  simp [slice]


abbrev payoutId : Nat := 0xa9059cbb
abbrev collectId : Nat := 0x23b872dd

def staged (m : Bytes) (id n x : Nat) :=
  write 4 id ++ (gap m n ++ write 32 x)

def middle (m : Bytes) (src x : Nat) :=
  (write 4 collectId ++ write 32 src) ++ ((gap m 64).drop 32 ++ write 32 x)

@[simp] theorem staged_length (m : Bytes) (id n x : Nat) :
    (staged m id n x).length = 4 + (n+32) := by simp [staged]

@[simp] theorem middle_length (m : Bytes) (src x : Nat) :
    (middle m src x).length = 100 := by simp [middle]

theorem finishPayout (m : Bytes) (to x : Nat) :
    put (staged m payoutId 32 x) 4 (write 32 to) =
      write 4 payoutId ++ (write 32 to ++ write 32 x) := by
  rw [staged,field (by simp) (by simp),List.drop_eq_nil_of_le (by simp),List.nil_append]

theorem putSender (m : Bytes) (src x : Nat) :
    put (staged m collectId 64 x) 4 (write 32 src) = middle m src x := by
  rw [staged,field (by simp) (by simp),middle,List.append_assoc]

theorem finishCollect (m : Bytes) (src dst x : Nat) :
    put (middle m src x) 36 (write 32 dst) =
      write 4 collectId ++ (write 32 src ++ (write 32 dst ++ write 32 x)) := by
  rw [middle,field (by simp) (by simp),List.drop_eq_nil_of_le (by simp),List.nil_append,
    List.append_assoc]

end FormalEVM.Market.Token.Memory
