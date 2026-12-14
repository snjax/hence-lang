import FormalEVM.Proof.Account.Migration
import FormalEVM.World.StraightStorage

namespace FormalEVM.Proof.Account.Proxy
open World
set_option maxRecDepth 6000
set_option maxHeartbeats 300000

def tag := EVM.modulus - 1
theorem reserved : 2^160 < tag := by decide

def selector := 0xd55ec697
theorem abi : EVM.methodID "upgrade()" = selector := by decide +kernel

/-- The final byte of the selector is nonzero. Right-padding calldata
    shorter than four bytes cannot enter this branch. -/
theorem full {data : Bytes} (hit : EVM.read 4 data = selector) : 4 ≤ data.length := by
  apply Nat.le_of_not_gt
  intro short
  have empty : data.drop 3 = [] := List.drop_eq_nil_of_le (by omega)
  have nz : selector % 256 ≠ 0 := by decide
  change EVM.read (3+1) data = selector at hit
  rw [EVM.read_split,empty,show EVM.read 1 [] = 0 from rfl] at hit
  apply nz
  rw [←hit]
  simp

/-- Immutable admin and implementation addresses; the only proxy state is
    a bit in a slot above the complete 160-bit address domain. -/
structure Config where
  admin : Address
  first : Address
  second : Address

namespace Config

variable (d : Config)
def delta := (d.second.val + 2^160 - d.first.val) % 2^160

def runtime : Bytes :=
  [95,53,96,224,28,99,213,94,198,151,20,96,83,87,54,95,95,55,96,32,95,54,95,95,25,84,115] ++
  EVM.write 20 d.delta ++ [2,115] ++ EVM.write 20 d.first.val ++
  [1,90,244,21,96,79,87,61,95,243,91,95,95,253,91,51,115] ++
  EVM.write 20 d.admin.val ++ [20,21,52,23,96,79,87,96,1,95,25,85,0]

def creation : Bytes :=
  [52,96,13,87,96,119,128,96,17,95,57,95,243,91,95,95,253] ++ d.runtime

theorem jumps : EVM.jumpdests d.runtime = [83,79] := by rfl
theorem size : d.runtime.length = 119 := by rfl

def word (v : Nat) := (d.first.val + d.delta * v % EVM.modulus) % EVM.modulus
theorem link (v : Bool) :
    Fin.ofNat (2^160) (d.word v.toNat) = if v then d.second else d.first := by
  apply Fin.ext
  have a := d.first.isLt
  have b := d.second.isLt
  cases v
  · change ((d.first.val + d.delta * 0 % 2^256) % 2^256) % 2^160 = d.first.val
    rw [Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_eq_of_lt (show d.first.val < 2^256 by omega),Nat.mod_eq_of_lt a]
  · change ((d.first.val + d.delta * 1 % 2^256) % 2^256) % 2^160 = d.second.val
    have h : d.delta < 2^160 := Nat.mod_lt _ (by decide)
    rw [Nat.mul_one,Nat.mod_eq_of_lt (show d.delta < 2^256 by omega),
      Nat.mod_eq_of_lt (show d.first.val + d.delta < 2^256 by omega)]
    unfold delta
    omega

private theorem readAppend (n : Nat) (x : Nat) (tail : Bytes) :
    EVM.read n (EVM.write n x ++ tail) = EVM.read n (EVM.write n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [EVM.write,EVM.read,List.cons_append,List.headD_cons,List.tail_cons,ih]

theorem readDelta : EVM.read 20 (d.runtime.drop 27) = d.delta := by
  have he : d.runtime.drop 27 = EVM.write 20 d.delta ++ d.runtime.drop 47 := by rfl
  rw [he,readAppend,EVM.read_write]
  exact Nat.mod_eq_of_lt (show d.delta < 256^20 from Nat.mod_lt _ (by decide))

theorem readFirst : EVM.read 20 (d.runtime.drop 49) = d.first.val := by
  have he : d.runtime.drop 49 = EVM.write 20 d.first.val ++ d.runtime.drop 69 := by rfl
  rw [he,readAppend,EVM.read_write]
  exact Nat.mod_eq_of_lt d.first.isLt

theorem readAdmin : EVM.read 20 (d.runtime.drop 86) = d.admin.val := by
  have he : d.runtime.drop 86 = EVM.write 20 d.admin.val ++ d.runtime.drop 106 := by rfl
  rw [he,readAppend,EVM.read_write]
  exact Nat.mod_eq_of_lt d.admin.isLt

end Config

end FormalEVM.Proof.Account.Proxy
