import FormalEVM.Flash.Outbound

namespace FormalEVM.Flash.Outbound
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

private theorem word_injective {m n : Bytes} {k : Nat} (lm : m.length = k) (ln : n.length = k)
    (eq : EVM.read k m = EVM.read k n) : m = n := by
  induction k generalizing m n with
  | zero => simp_all
  | succ k ih =>
    cases m with
    | nil => contradiction
    | cons x m =>
      cases n with
      | nil => contradiction
      | cons y n =>
        have digit (z : UInt8) (xs : Bytes) :
            EVM.read (k+1) (z::xs) / 256^k = z.toNat := by
          simp only [EVM.read,List.headD_cons,List.tail_cons,Nat.mul_comm z.toNat,
            Nat.mul_add_div (show 0 < 256^k from Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt (EVM.read_lt k xs),Nat.add_zero]
        have same : x = y := UInt8.toNat_inj.mp (by rw [←digit x m,←digit y n,eq])
        subst y
        simp only [EVM.read,List.headD_cons,List.tail_cons,Nat.add_right_inj] at eq
        rw [ih (by simpa using lm) (by simpa using ln) eq]

theorem returnBytes {m : Bytes} (long : 32 ≤ m.length) :
    m.take 32 = EVM.write 32 (EVM.read 32 m) := by
  have take (n : Nat) (bs : Bytes) : EVM.read n (bs.take n) = EVM.read n bs := by
    induction n generalizing bs with
    | zero => rfl
    | succ n ih => cases bs <;> simp [EVM.read,ih]
  apply word_injective (k := 32) (by simp [long]) (by simp)
  rw [take,EVM.read_write,Nat.mod_eq_of_lt (EVM.read_lt _ _)]

variable (c : Outbound)

def output (n : Nat) := scratch (n::c.x::c.y::c.tail)
def copy (m : Bytes) := EVM.put c.memory 0 (m.take 32)

theorem copied {m : Bytes} (long : 32 ≤ m.length) : c.copy m = c.output (EVM.read 32 m) := by
  rw [copy,returnBytes long,EVM.put]
  rw [show (EVM.write 32 (EVM.read 32 m)).isEmpty = false from rfl,
    ite_eq_right (by decide),EVM.write_length]
  rfl

theorem space (m : Bytes) : 32 ≤ (c.copy m).length := by
  rw [copy,EVM.put]
  split <;> simp [c.length,EVM.slice] <;> omega

def Accepted (e : Exit) :=
  e.success = true ∧ 32 ≤ (data e).length ∧
    (c.site.boolean = true → EVM.read 32 (data e) = 1)

theorem charge_iff (e : Exit) :
    c.site.Valid (if e.success then 1 else 0) (data e).length (c.copy (data e)) ↔
    c.Accepted e := by
  by_cases long : 32 ≤ (data e).length
  · have first : EVM.read 32 (c.output (EVM.read 32 (data e))) = EVM.read 32 (data e) :=
      Wire.read_word _ (EVM.read_lt _ _) _
    simp [Site.Valid,Accepted,c.copied long,first]
  · simp [Site.Valid,Accepted,long]

theorem decoded (e : Exit) :
    c.Accepted e ↔
    Wire.decode (if c.site.boolean then .bool else .uint) e =
      .value (if c.site.boolean then 1 else EVM.read 32 (data e)) := by
  cases e with
  | returned bytes =>
    have lt : EVM.read 32 bytes < 2^256 := EVM.read_lt _ _
    cases mode : c.site.boolean <;>
      simp [Accepted,mode,Wire.decode,Exit.success,data,DSL.Ty.fits,lt] <;>
      (repeat' split) <;> simp_all <;> omega
  | _ => cases c.site.boolean <;> simp [Accepted,Exit.success,Wire.decode]

end FormalEVM.Flash.Outbound
