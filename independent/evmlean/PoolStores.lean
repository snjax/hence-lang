import FormalEVM.V1.Commit

/-! Settlement paths with no assumptions on the transferred amounts.
    The shifts, OR and modular operations match the physical writes even
    for unsound entry balances. In the protocol domain the two lemmas
    below identify them with ordinary packed natural reserves. -/
namespace FormalEVM.Bridge.ERC20.Pool
open FormalEVM.EVM
open FormalEVM.V1 (code arg seedLog swapLog packedReserves)
open FormalEVM.V1.Commit
open FormalEVM.DSL.Examples.V1 (Direction)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def seedWord (a b : Nat) := (if 128 < 256 then (b <<< 128) % modulus else 0) ||| a

def tradeWord (d : Direction) (x y dx dy : Nat) :=
  let a := (x+dx) % modulus
  let b := (y+modulus-dy) % modulus
  match d with
  | .aToB => seedWord a b
  | .bToA => seedWord b a

theorem seedPacked {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) :
    seedWord a b = packedReserves a b := combine ha hb

theorem tradePacked {x y dx dy : Nat} (d : Direction) (plus : x + dx < 2^128)
    (minus : dy ≤ y) (small : y - dy < 2^128) :
    tradeWord d x y dx dy = V1.Quote.reserves d (x+dx) (y-dy) := by
  have sub : (y + modulus - dy) % modulus = y - dy := by
    rw [show y + modulus - dy = y - dy + modulus by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^128 < modulus))]
  unfold tradeWord
  rw [sub,Nat.mod_eq_of_lt (Nat.lt_trans plus (by decide : 2^128 < modulus))]
  cases d
  · exact seedPacked plus small
  · exact seedPacked small plus

variable (i : Input) (e : Storage.Env) (s : Storage.State)

def initialStore (a b : Nat) :=
  let v := seedWord a b
  let after := ((s.store e 0 v).store e 1 v).store e 2 e.caller
  appendLog after (seedLog e.self e.caller a b)

theorem seedPath (w : e.static = false) :
    Storage.Measured code i e (seedStart i e) s (seedFee e s (seedWord (arg i 4) (arg i 36)))
      (seedEnd i e) (initialStore e s (arg i 4) (arg i 36)) := by
  let v := seedWord (arg i 4) (arg i 36)
  let m := seedMem e.self (arg i 4) (arg i 36)
  let u := s.store e 0 v
  let t := u.store e 1 v
  have h := seedData i e s e.caller e.self (arg i 36)
  have one := h.trans (Storage.writeStep rfl w (by simp))
  have two := (one.trans (shareKey i e u v m)).trans (Storage.writeStep rfl w (by simp))
  have three := (two.trans (ownerKey i e t m)).trans (Storage.writeStep rfl w (by simp))
  exact three.trans (logSeed i e _ w _ _)

def exchangeStore (d : Direction) (x y dx dy : Nat) :=
  let logged := appendLog s (swapLog e.self e.caller d.inAsset dx dy)
  logged.store e 0 (tradeWord d x y dx dy)

def exchangeFee (d : Direction) (x y dx dy : Nat) :=
  ((Storage.Meter.fixed (23 + 2012 + packCost d)).seq
      (.put s e 0 (tradeWord d x y dx dy))).seq (.fixed 6)

theorem reservesPath (d : Direction) (mode x y dx dy : Nat) (m : Bytes) :
    Storage.Plain code i e ⟨732,[dx,dy,x,y,d.inAsset,mode],m⟩ s (packCost d)
      ⟨752,[0,tradeWord d x y dx dy,d.inAsset,mode],m⟩ s := by
  have h := changeReserves i e s dx dy x y d.inAsset mode m
  cases d
  · exact Storage.join h (pack i e s _ _ 30 mode m)
  · exact Storage.join (Storage.join h (rev i e s _ _ 40 mode m)) (pack i e s _ _ 40 mode m)

theorem tradePath (w : e.static = false) (d : Direction) (buy : Bool) (x y dx dy : Nat) :
    Storage.Measured code i e (tradeStart e d buy x y dx dy) s (exchangeFee e s d x y dx dy)
      (tradeEnd buy dx dy) (exchangeStore e s d x y dx dy) := by
  have h := logTrade i e s w x y dx dy d.inAsset buy.toNat
  have k := Storage.join h (reservesPath i e _ d buy.toNat _ _ _ _ _)
  have write := k.trans (Storage.writeStep rfl w (by simp))
  exact write.trans (tradeUnlock i e _ _ _ _)

end FormalEVM.Bridge.ERC20.Pool
