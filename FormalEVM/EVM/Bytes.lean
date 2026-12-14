namespace FormalEVM.EVM

abbrev Bytes := List UInt8
abbrev modulus : Nat := 2^256

/-- Big endian, right padded with zeros as for CALLDATALOAD and PUSH. -/
def read : Nat → Bytes → Nat
  | 0, _ => 0
  | n+1, bs => (bs.headD 0).toNat * 256^n + read n bs.tail

def write : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => UInt8.ofNat (x / 256^n) :: write n x

theorem read_lt (n : Nat) (bs : Bytes) : read n bs < 256^n := by
  induction n generalizing bs with
  | zero => simp [read]
  | succ n ih =>
    have h := Nat.mul_le_mul_right (256^n) (UInt8.toNat_lt (bs.headD 0))
    rw [Nat.succ_mul] at h
    rw [read, Nat.pow_succ', show 256 = 2^8 from rfl]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ih bs.tail) _) h

theorem read_split (m n : Nat) (bs : Bytes) :
    read (m+n) bs = read m bs * 256^n + read n (bs.drop m) := by
  induction m generalizing bs with
  | zero => simp [read]
  | succ m ih =>
    rw [Nat.succ_add, read, ih, read, Nat.pow_add, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc, show bs.tail = bs.drop 1 from by cases bs <;> rfl, List.drop_drop, Nat.add_comm 1]

theorem selector (bs : Bytes) : read 32 bs >>> 224 = read 4 bs := by
  rw [Nat.shiftRight_eq_div_pow, read_split 4 28, show 2^224 = (256:Nat)^28 from rfl,
      Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (read_lt _ _), Nat.add_zero]

@[simp] theorem write_length (n x) : (write n x).length = n := by
  induction n <;> simp_all [write]

theorem read_write (n x) : read n (write n x) = x % 256^n := by
  induction n with
  | zero => simp [read, Nat.mod_one]
  | succ n ih =>
    simp only [write,read,List.headD_cons,List.tail_cons,ih]
    change (x / 256^n % 256) * 256^n + x % 256^n = _
    rw [Nat.pow_succ, Nat.mul_comm ((x / 256^n) % 256)]
    rw [Nat.add_comm, Nat.mod_mul]

end FormalEVM.EVM
