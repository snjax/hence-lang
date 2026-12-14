import FormalEVM.Stable.SeedCommitPaths
import FormalEVM.Stable.Storage
import FormalEVM.Proof.Fees
import FormalEVM.Token.Address

namespace FormalEVM.Stable
open EVM
open Storage (Meter)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def seedTopic : Nat := keccak "Seed(address,uint256)".toUTF8.toList

def seedLog (self caller shares : Nat) : Storage.Log :=
  ⟨self,[seedTopic,caller],write 32 shares⟩

namespace SeedCommit

def quantity (i : Input) := 10^12 * Token.arg i 4

def appendLog (s : Storage.State) (event : Storage.Log) :=
  {s with logs := s.logs ++ [event]}

def seeded (e : Storage.Env) (s : Storage.State) (v : Nat) :=
  let reserves := ((s.store e 30 v).store e 40 v).store e 50 v
  let issued := reserves.store e totalKey (supplyWord (3*v) e.caller)
  appendLog issued (seedLog e.self e.caller (3*v))

def fee (e : Storage.Env) (s : Storage.State) (v : Nat) :=
  let a := s.store e 30 v
  let b := a.store e 40 v
  let c := b.store e 50 v
  let m1 := (Meter.fixed 7).seq (.put s e 30 v)
  let m2 := (m1.seq (.fixed 6)).seq (.put a e 40 v)
  let m3 := (m2.seq (.fixed 6)).seq (.put b e 50 v)
  let m4 := (m3.seq (.fixed 32)).seq (.put c e totalKey (supplyWord (3*v) e.caller))
  m4.seq (.fixed (10 + 1381 + 4))

/-- Four cold stores at full price, the event and final lock release. -/
def reserve := 89946

theorem bound (e : Storage.Env) (s : Storage.State) (v : Nat) :
    ((fee e s v).seq (.fixed 100)).need ≤ reserve := by
  let a := s.store e 30 v
  let b := a.store e 40 v
  let c := b.store e 50 v
  have one := (Meter.fixedWithin 7).seq (Meter.putWithin s e 30 v)
  have two := (one.seq (Meter.fixedWithin 6)).seq (Meter.putWithin a e 40 v)
  have three := (two.seq (Meter.fixedWithin 6)).seq (Meter.putWithin b e 50 v)
  have four := (three.seq (Meter.fixedWithin 32)).seq
    (Meter.putWithin c e totalKey (supplyWord (3*v) e.caller))
  exact ((four.seq (Meter.fixedWithin (10+1381+4))).seq (Meter.fixedWithin 100)).2

theorem binding : read 32 (code.drop 489) = seedTopic := by decide +kernel
attribute [local irreducible] seedTopic

theorem packed {n sender : Nat} (low : n < 2^96) (high : sender < 2^160) :
    ((if 96 < 256 then (sender <<< 96) % modulus else 0) ||| n) = supplyWord n sender := by
  have small : sender <<< 96 < modulus := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right high (by decide : 0 < 2^96)
  rw [ite_eq_left (by decide),Nat.mod_eq_of_lt small,←Nat.shiftLeft_add_eq_or_of_lt low,
    Nat.shiftLeft_eq,Nat.add_comm]
  rfl

variable (i : Input) (e : Storage.Env) (s : Storage.State)

def memory (first : Nat) :=
  write 32 first ++ write 32 e.caller ++ write 32 e.self ++ write 32 (Token.arg i 4)

def start := EVM.Frame.mk 460 [quantity i] (memory i e 1)

def last := EVM.Frame.mk 527 [0,0] (memory i e (3*quantity i))

theorem event (w : e.static = false) (shares : Nat) :
    Storage.Plain code i e ⟨487,[],memory i e shares⟩ s (10 + 1381 + 4)
      ⟨527,[0,0],memory i e shares⟩ (appendLog s (seedLog e.self e.caller shares)) := by
  let m := memory i e shares
  have len : m.length = 128 := by simp [m,memory]
  have h := topics i e s m
  rw [binding] at h
  refine Storage.join (Storage.join h (Storage.one (g := 1381) (b := ⟨525,[],m⟩)
    (t := appendLog s (seedLog e.self e.caller shares)) ?_ (by simp))) (unlock i e _ m)
  change Storage.extra 0xa2 e ⟨524,[0,32,seedTopic,e.caller],m⟩ s = _
  simp only [Storage.extra,w,expand,Storage.extend,len]
  rfl

theorem commit (w : e.static = false) (low : 3*quantity i < 2^96) (high : e.caller < 2^160) :
    Storage.Measured code i e (start i e) s (fee e s (quantity i))
      (last i e) (seeded e s (quantity i)) := by
  let v := quantity i
  let m := memory i e 1
  let a := s.store e 30 v
  let b := a.store e 40 v
  let c := b.store e 50 v
  have one := (firstKey i e s v m).trans (Storage.writeStep rfl w (by simp))
  have two := (one.trans (secondKey i e a v m)).trans (Storage.writeStep rfl w (by simp))
  have three := (two.trans (thirdKey i e b v m)).trans (Storage.writeStep rfl w (by simp))
  have data := seedData i e c v e.caller e.self (Token.arg i 4)
  have small : 3*v < modulus := Nat.lt_trans low (by decide +kernel)
  rw [Nat.mod_eq_of_lt small,packed low high] at data
  have four := (three.trans data).trans (Storage.writeStep rfl w (by simp))
  exact four.trans (event i e _ w _)

end SeedCommit
end FormalEVM.Stable
