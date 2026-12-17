import FormalEVM.IR.Auto.Dynamic

/-! Rewrite the actual SHR/SHL mask emitted for a last ABI word into a
    bounded DSL byte slice. No assumptions on adjacent or overlapping data. -/
namespace FormalEVM.IR.Auto.Dynamic
open EVM
open DSL.Bounded (number)
set_option maxHeartbeats 550000

theorem asNumber (n : Nat) (bs : Bytes) : EVM.read n bs = number n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => rw [EVM.read,number,ih]

theorem readTake (n : Nat) (bs : Bytes) :
    EVM.read n (bs.take n) = EVM.read n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp only [List.take_succ_cons,EVM.read,List.headD_cons,List.tail_cons,ih]

theorem readLong (bs : Bytes) {k : Nat} (wide : 32 ≤ k) :
    EVM.read 32 bs = number 32 (bs.take k) := by
  rw [← asNumber,← readTake 32 (bs.take k),List.take_take,Nat.min_eq_left wide,readTake]

theorem readPad (bs : Bytes) (m n : Nat) :
    EVM.read (m+n) (bs.take m) = EVM.read m bs * 256^n := by
  have zero : EVM.read n [] = 0 := by induction n <;> simp_all [EVM.read]
  rw [read_split,readTake,List.drop_take_self,zero,Nat.add_zero]

attribute [local irreducible] EVM.read number

def cutWord (w bits : Nat) :=
  if bits < 256 then ((w >>> bits) <<< bits) % modulus else 0

theorem padWord (bs : Bytes) {n : Nat} (room : n ≤ 32) :
    cutWord (EVM.read 32 bs) (8*(32-n)) = number 32 (bs.take n) := by
  by_cases z : n = 0
  · subst n
    have zero : EVM.read 32 [] = 0 := by
      have eq := readPad [] 0 32
      change EVM.read 32 [] = EVM.read 0 [] * 256^32 at eq
      rw [eq,EVM.read,Nat.zero_mul]
    rw [← asNumber,List.take_zero,zero]
    rfl
  let k := 32 - n
  have bits : 8*k < 256 := by unfold k; omega
  have size : n+k = 32 := by unfold k; omega
  have power : 2 ^ (8*k) = 256 ^ k := by rw [Nat.pow_mul]
  have head : EVM.read 32 bs >>> (8*k) = EVM.read n bs := by
    rw [Nat.shiftRight_eq_div_pow,power,← size,read_split,Nat.mul_comm,
      Nat.mul_add_div (by exact Nat.pow_pos (by decide)),Nat.div_eq_of_lt (read_lt _ _),Nat.add_zero]
  have pad := readPad bs n k
  rw [size] at pad
  rw [cutWord,ite_eq_left bits,head,Nat.shiftLeft_eq,power,← pad,
    Nat.mod_eq_of_lt (show EVM.read 32 (bs.take n) < modulus from read_lt _ _),asNumber]

/-- A last word at any constant word boundary, including a partial first
    word. Tight bounds justify removal of modular arithmetic. -/
theorem cutLast (bs : Bytes) {len base : Nat} (offset : base ≤ len) (cap : len ≤ base+32)
    (small : base ≤ 2^64) :
    cutWord (EVM.read 32 (bs.drop base))
      ((8*(base+32) + modulus - (8*len % modulus)) % modulus) =
    number 32 ((bs.take len).drop base) := by
  have bits : (8*(base+32) + modulus - (8*len % modulus)) % modulus =
      8 * (32 - (len-base)) := by
    unfold modulus
    rw [Nat.mod_eq_of_lt (show 8*len < 2^256 from by omega),
        show 8*(base+32) + 2^256 - 8*len = 8 * (32 - (len-base)) + 2^256 from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [bits,List.drop_take,padWord _ (by omega)]

theorem clipped (bs : Bytes) {len : Nat} (h : len ≤ 32) :
    cutWord (EVM.read 32 bs) ((256 + modulus - (8*len % modulus)) % modulus) =
      number 32 (bs.take len) :=
  cutLast bs (base := 0) (Nat.zero_le _) h (Nat.zero_le _)

end FormalEVM.IR.Auto.Dynamic
