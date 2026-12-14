import FormalEVM.EVM.Machine

namespace FormalEVM.Stable
open EVM

/-- 32-byte aligned memory words in increasing address order. -/
def scratch (xs : List Nat) := xs.flatMap (write 32)

@[simp] theorem scratch_size (xs : List Nat) : (scratch xs).length = xs.length*32 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (write 32 x ++ scratch xs).length = _
    rw [List.length_append,write_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem scratch_read {x : Nat} {xs : List Nat} {addr : Nat}
    (atWord : xs[addr / 32]? = some x) (aligned : addr % 32 = 0) (word : x < modulus) :
    read 32 ((scratch xs).drop addr) = x := by
  have readTail (n v : Nat) (ys : Bytes) :
      read n (write n v ++ ys) = read n (write n v) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [write,List.cons_append,EVM.read,List.headD_cons,List.tail_cons,ih]
  have addr_eq : addr = addr/32*32 := by omega
  rw [addr_eq]
  clear addr_eq
  generalize addr/32 = k at *
  induction xs generalizing k with
  | nil => simp at atWord
  | cons y ys ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atWord
      subst y
      change read 32 (write 32 x ++ scratch ys) = _
      rw [readTail,read_write,Nat.mod_eq_of_lt word]
    | succ k =>
      change read 32 ((write 32 y ++ scratch ys).drop ((k+1)*32)) = _
      rw [Nat.succ_mul,Nat.add_comm,←List.drop_drop,
          show (write 32 y ++ scratch ys).drop 32 = scratch ys by
            simp]
      exact ih k (by simpa using atWord)

end FormalEVM.Stable
