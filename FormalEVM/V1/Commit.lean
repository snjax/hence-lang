import FormalEVM.Proof.Meter
import FormalEVM.V1.CommitMath
import FormalEVM.V1.Events
import FormalEVM.V1.Dispatch

namespace FormalEVM.V1.Commit
open EVM DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem seedBinding : read 32 (code.drop 418) = seedTopic := by decide +kernel
theorem swapBinding : read 32 (code.drop 695) = swapTopic := by decide +kernel
attribute [local irreducible] seedTopic swapTopic

def appendLog (s : Storage.State) (event : Storage.Log) :=
  {s with logs := s.logs ++ [event]}

variable (i : Input) (e : Storage.Env) (s : Storage.State)

theorem logSeed (w : e.static = false) (a b : Nat) :
    Storage.Plain code i e ⟨416,[],seedMem e.self a b⟩ s (10 + 1637 + 4)
      ⟨456,[0,0],seedMem e.self a b⟩ (appendLog s (seedLog e.self e.caller a b)) := by
  let m := seedMem e.self a b
  have len : m.length = 128 := by simp [m,seedMem]
  have topics := seedTopics i e s m
  rw [seedBinding] at topics
  refine Storage.join (Storage.join topics (Storage.one (g := 1637) (b := ⟨454,[],m⟩)
    (t := appendLog s (seedLog e.self e.caller a b)) ?_ (by simp))) (seedUnlock i e _ m)
  change Storage.extra 0xa2 e ⟨453,[0,64,seedTopic,e.caller],m⟩ s = _
  simp only [Storage.extra,w,expand,Storage.extend,len]
  rfl

theorem logTrade (w : e.static = false) (x y dx dy asset mode : Nat) :
    Storage.Plain code i e
      ⟨688,[dx,dy,x,y,asset,mode],write 32 1 ++ write 32 e.caller ++ write 32 dy ++ write 32 dx⟩
      s (23 + 2012) ⟨732,[dx,dy,x,y,asset,mode],tradeMem dx dy⟩
      (appendLog s (swapLog e.self e.caller asset dx dy)) := by
  let m := tradeMem dx dy
  have len : m.length = 128 := by simp [m,tradeMem]
  have h := tradeData i e s dx dy x y asset mode e.caller
  rw [swapBinding] at h
  refine Storage.join h (Storage.one ?_ (by simp))
  change Storage.extra 0xa3 e
    ⟨731,[32,64,swapTopic,e.caller,asset,dx,dy,x,y,asset,mode],m⟩ s = _
  simp only [Storage.extra,w,expand,Storage.extend,len]
  rfl

open Storage (Meter)

def seedFee (v : Nat) :=
  let u := s.store e 0 v
  let t := u.store e 1 v
  ((((((Meter.fixed 43).seq (.put s e 0 v)).seq (.fixed 3)).seq (.put u e 1 v)).seq
    (.fixed 5)).seq (.put t e 2 e.caller)).seq (.fixed (10 + 1637 + 4))

def seeded (a b : Nat) :=
  let v := packedReserves a b
  let after := ((s.store e 0 v).store e 1 v).store e 2 e.caller
  appendLog after (seedLog e.self e.caller a b)

def seedStart := EVM.Frame.mk 389 []
  (write 32 1 ++ write 32 e.caller ++ write 32 e.self ++ write 32 (arg i 36))

def seedEnd := EVM.Frame.mk 456 [0,0] (seedMem e.self (arg i 4) (arg i 36))

theorem seed (w : e.static = false) (ha : arg i 4 < 2^128) (hb : arg i 36 < 2^128) :
    Storage.Measured code i e (seedStart i e) s (seedFee e s (packedReserves (arg i 4) (arg i 36)))
      (seedEnd i e) (seeded e s (arg i 4) (arg i 36)) := by
  let v := packedReserves (arg i 4) (arg i 36)
  let m := seedMem e.self (arg i 4) (arg i 36)
  let u := s.store e 0 v
  let t := u.store e 1 v
  have h := seedData i e s e.caller e.self (arg i 36)
  unfold arg at ha hb
  rw [combine ha hb] at h
  have one := h.trans (Storage.writeStep rfl w (by simp))
  have two := (one.trans (shareKey i e u v m)).trans (Storage.writeStep rfl w (by simp))
  have three := (two.trans (ownerKey i e t m)).trans (Storage.writeStep rfl w (by simp))
  exact three.trans (logSeed i e _ w _ _)

def traded (d : Direction) (x y dx dy : Nat) :=
  let v := Quote.reserves d (x + dx) (y - dy)
  let afterLog := appendLog s (swapLog e.self e.caller d.inAsset dx dy)
  afterLog.store e 0 v

def tradeFee (d : Direction) (x y dx dy : Nat) :=
  let v := Quote.reserves d (x + dx) (y - dy)
  ((Meter.fixed (23 + 2012 + packCost d)).seq (.put s e 0 v)).seq (.fixed 6)

def tradeStart (d : Direction) (buy : Bool) (x y dx dy : Nat) :=
  EVM.Frame.mk 688 [dx,dy,x,y,d.inAsset,buy.toNat]
    (write 32 1 ++ write 32 e.caller ++ write 32 dy ++ write 32 dx)

def tradeEnd (buy : Bool) (dx dy : Nat) := EVM.Frame.mk 756 [0,0,buy.toNat] (tradeMem dx dy)

variable {x y dx dy : Nat}

theorem trade (w : e.static = false) (d : Direction) (buy : Bool)
    (plus : x + dx < 2^128) (minus : dy ≤ y) (small : y - dy < 2^128) :
    Storage.Measured code i e (tradeStart e d buy x y dx dy) s (tradeFee e s d x y dx dy)
      (tradeEnd buy dx dy) (traded e s d x y dx dy) := by
  have h := logTrade i e s w x y dx dy d.inAsset buy.toNat
  have k := Storage.join h (newReserves i e _ d buy.toNat _ plus minus small)
  have write := k.trans (Storage.writeStep rfl w (by simp))
  exact write.trans (tradeUnlock i e _ _ _ _)

end FormalEVM.V1.Commit
