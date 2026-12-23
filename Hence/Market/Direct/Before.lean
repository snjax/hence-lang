import Hence.Market.Layout
import Hence.Market.Direct.Plan

namespace Hence.Market.Direct
open EVM World.Execution

set_option maxRecDepth 48000
set_option maxHeartbeats 2300000

theorem subtract {x y : Nat} (word : x < modulus) (safe : y ≤ x) :
    (x+modulus-y)%modulus = x-y := by
  rw [show x+modulus-y = x-y+modulus by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

section Reserve

variable (d : Snapshot) (to r : Nat) (m : Bytes) (len : m.length = 64) (rd : EVM.read 32 m = r)
include len rd

theorem beforeEtherIn (ok : (env d).Valid) (min : Nat) :
    ReadPath code d ⟨2240,[min,to],m⟩ 54
      ⟨1242,[d.balance-d.input.value,r,d.input.value,2260,min,to],m⟩ := by
  walk dest,push2 2260,value,zero
  refine ReadPath.first (ReadPath.load (by decide +kernel) (by simp [len]) (x:=r)
    (by simpa using rd) (by simp)) (by decide) ?_
  walk value,selfbalance,dup2,dup2,lt,push1 63,branch
  have safe : d.input.value ≤ d.balance := ok.payment
  simp only [Proof.flag_zero,Nat.not_lt,ite_eq_left safe]
  walk sub,push2 1242,jump
  rw [subtract (x:=d.balance) ok.balance safe]
  exact .refl _

theorem beforeEtherOut (ok : (env d).Valid) :
    ReadPath code d ⟨2303,[to],m⟩ 58
      ⟨1284,[d.balance-d.input.value,r,arg d 4,2325,to],m⟩ := by
  walk dest,push2 2325,push1 4,arg,zero
  refine ReadPath.first (ReadPath.load (by decide +kernel) (by simp [len]) (x:=r)
    (by simpa using rd) (by simp)) (by decide) ?_
  walk value,selfbalance,dup2,dup2,lt,push1 63,branch
  have safe : d.input.value ≤ d.balance := ok.payment
  simp only [Proof.flag_zero,Nat.not_lt,ite_eq_left safe]
  walk sub,push2 1284,jump
  rw [subtract (x:=d.balance) ok.balance safe]
  exact .refl _

theorem beforeTokenIn :
    ReadPath code d ⟨2447,[to],m⟩ 31 ⟨1242,[r,d.balance,arg d 4,Layout.tiPrice,to],m⟩ := by
  walk dest,push2 Layout.tiPrice,push1 4,arg,selfbalance,zero
  refine ReadPath.first (ReadPath.load (by decide +kernel) (by simp [len]) (x:=r)
    (by simpa using rd) (by simp)) (by decide) ?_
  walk push2 1242,jump
  exact .refl _

theorem beforeTokenOut :
    ReadPath code d ⟨Layout.toReserve,[to],m⟩ 31 ⟨1284,[r,d.balance,arg d 4,Layout.toPrice,to],m⟩ := by
  walk dest,push2 Layout.toPrice,push1 4,arg,selfbalance,zero
  refine ReadPath.first (ReadPath.load (by decide +kernel) (by simp [len]) (x:=r)
    (by simpa using rd) (by simp)) (by decide) ?_
  walk push2 1284,jump
  exact .refl _

end Reserve
end Hence.Market.Direct
