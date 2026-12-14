import FormalEVM.V1.CommitPaths
import FormalEVM.V1.Quote

namespace FormalEVM.V1.Commit
open EVM DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 700000

theorem combine {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) :
    ((if 128 < 256 then (b <<< 128) % modulus else 0) ||| a) = packedReserves a b := by
  have small : b <<< 128 < modulus := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right hb (by decide : 0 < 2^128)
  rw [ite_eq_left (by decide),Nat.mod_eq_of_lt small,← Nat.shiftLeft_add_eq_or_of_lt ha,
    Nat.shiftLeft_eq, Nat.add_comm]
  rfl

def packCost (d : Direction) := if 30 = d.inAsset then 37 + 12 else 37 + 3 + 12

variable {x y dx dy : Nat}

theorem newReserves (i : Input) (e : Storage.Env) (s : Storage.State)
    (d : Direction) (mode : Nat) (m : Bytes)
    (plus : x + dx < 2^128) (minus : dy ≤ y) (small : y - dy < 2^128) :
    Storage.Plain code i e ⟨732,[dx,dy,x,y,d.inAsset,mode],m⟩ s (packCost d)
      ⟨752,[0,Quote.reserves d (x+dx) (y-dy),d.inAsset,mode],m⟩ s := by
  have h := changeReserves i e s dx dy x y d.inAsset mode m
  have sub : (y + modulus - dy) % modulus = y - dy := by
    rw [show y + modulus - dy = y - dy + modulus by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^128 < modulus))]
  rw [sub,Nat.mod_eq_of_lt (Nat.lt_trans plus (by decide : 2^128 < modulus))] at h
  cases d
  · have p := pack i e s (y-dy) (x+dx) 30 mode m
    rw [combine plus small] at p
    exact Storage.join h p
  · have p := pack i e s (x+dx) (y-dy) 40 mode m
    rw [combine small plus] at p
    exact Storage.join (Storage.join h (rev i e s (y-dy) (x+dx) 40 mode m)) p

def tradeMem (dx dy : Nat) := write 32 1 ++ write 32 dx ++ write 32 dy ++ write 32 dx
def seedMem (pool a b : Nat) := write 32 a ++ write 32 b ++ write 32 pool ++ write 32 b

def reply (buy : Bool) (dx dy : Nat) :=
  if buy then write 32 dx else write 32 dy

theorem chooseReturn (i : Input) (e : Storage.Env) (s : Storage.State) (buy : Bool) (dx dy : Nat) :
    Storage.Plain code i e ⟨757,[buy.toNat],tradeMem dx dy⟩ s 18
      ⟨766,[if buy then 32 else 64,32],tradeMem dx dy⟩ s := by
  cases buy <;> exact choose i e s _ _

theorem returned (i : Input) (buy : Bool) (dx dy : Nat) :
    EVM.step code i ⟨766,[if buy then 32 else 64,32],tradeMem dx dy⟩ =
      .halt 0 false (reply buy dx dy) := by
  have len : (tradeMem dx dy).length = 128 := by simp [tradeMem]
  change Action.halt (expand (tradeMem dx dy) (if buy then 32 else 64) 32) false
    (slice (tradeMem dx dy) (if buy then 32 else 64) 32) = _
  rw [expand,len]
  cases buy <;> rfl

end FormalEVM.V1.Commit
