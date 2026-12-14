import FormalEVM.Liquidity.Dispatch
import FormalEVM.Liquidity.CommitEvents
import FormalEVM.Liquidity.CommitMath

namespace FormalEVM.Liquidity.Commit
open EVM
open Storage (Meter)
open V1 (seedLog packedReserves)
open V1.Commit (combine appendLog seedMem)
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

variable (i : Input) (e : Storage.Env) (st : Storage.State)

def seedFee (a b : Nat) :=
  let v := packedReserves a b
  let u := st.store e 0 v
  let z := u.store e 1 a
  let start := ((Meter.fixed 43).seq (.put st e 0 v)).seq (.fixed 6)
  let supply := (start.seq (.put u e 1 a)).seq (.fixed 8)
  (supply.seq (.put z e (slotOf e.caller) a)).seq (.fixed (10 + 1637 + 4))

def seeded (a b : Nat) :=
  let v := packedReserves a b
  let after := ((st.store e 0 v).store e 1 a).store e (slotOf e.caller) a
  appendLog after (seedLog e.self e.caller a b)

def seedStart := EVM.Frame.mk 869 []
  (write 32 1 ++ write 32 e.caller ++ write 32 256 ++ write 32 (arg i 36))

def seedEnd := EVM.Frame.mk 938 [0,0] (seedMem 256 (arg i 4) (arg i 36))

theorem seed (w : e.static = false) (addr : e.caller < 2^160)
    (ha : arg i 4 < 2^128) (hb : arg i 36 < 2^128) :
    Storage.Measured code i e (seedStart i e) st (seedFee e st (arg i 4) (arg i 36))
      (seedEnd i) (seeded e st (arg i 4) (arg i 36)) := by
  let a := arg i 4
  let b := arg i 36
  let v := packedReserves a b
  let m := seedMem 256 a b
  let u := st.store e 0 v
  let z := u.store e 1 a
  have h := seedData i e st e.caller b
  unfold arg at ha hb
  rw [combine ha hb] at h
  have one := h.trans (Storage.writeStep rfl w (by simp))
  have two := (one.trans (seedSupply i e u a m)).trans (Storage.writeStep rfl w (by simp))
  have lp := seedKey i e z a m
  rw [key e.caller addr] at lp
  have three := (two.trans lp).trans (Storage.writeStep rfl w (by simp))
  exact three.trans (logSeed i e _ w a b)

def provideFee (x y s a b t : Nat) :=
  let v := packedReserves (x+a) (y+b)
  let k := slotOf e.caller
  let u := st.store e 0 v
  let z := u.store e 1 (s+t)
  let start := ((Meter.fixed 43).seq (.put st e 0 v)).seq (.fixed 12)
  let supply := (start.seq (.put u e 1 (s+t))).seq (.fixed 11)
  let load := (supply.seq (.fixed (Storage.sloadCost (z.warm k)))).seq (.fixed 12)
  (load.seq (.put (z.touch k) e k (st.current k + t))).seq (.fixed (10 + 1893 + 4))

def provided (x y s a b t : Nat) :=
  let v := packedReserves (x+a) (y+b)
  let k := slotOf e.caller
  let z := (st.store e 0 v).store e 1 (s+t)
  let after := (z.touch k).store e k (st.current k + t)
  appendLog after (provideLog e.self e.caller t a b)

def provideStart (x y s a b : Nat) := EVM.Frame.mk 1136 [b,a,packedReserves x y,s]
  (write 32 1 ++ write 32 e.caller ++ write 32 256 ++ write 32 b)

def provideEnd (a b : Nat) := EVM.Frame.mk 1215 [0,0] (provideMem (arg i 4) a b)

variable {x y s a b lp : Nat}

theorem provide (w : e.static = false) (addr : e.caller < 2^160)
    (left : x + a < 2^128) (right : y + b < 2^128)
    (total : s + arg i 4 < modulus) (units : st.current (slotOf e.caller) + arg i 4 < modulus) :
    Storage.Measured code i e (provideStart e x y s a b) st (provideFee e st x y s a b (arg i 4))
      (provideEnd i a b) (provided e st x y s a b (arg i 4)) := by
  let t := arg i 4
  let m := provideMem t a b
  let k := slotOf e.caller
  let u := st.store e 0 (packedReserves (x+a) (y+b))
  let z := u.store e 1 (s+t)
  have data := provideData i e st b a (packedReserves x y) s e.caller
  rw [combine (show a < 2^128 by omega) (show b < 2^128 by omega),addReserves left right] at data
  have one := data.trans (Storage.writeStep rfl w (by simp))
  have supply := provideSupply i e u s m
  unfold arg at total units
  rw [Nat.add_comm _ s,Nat.mod_eq_of_lt total] at supply
  have two := (one.trans supply).trans (Storage.writeStep rfl w (by simp))
  have slot := provideKey i e z m
  rw [key e.caller addr] at slot
  have load : Storage.Plain code i e ⟨1168,[k,k],m⟩ z (Storage.sloadCost (z.warm k))
      ⟨1169,[z.current k,k],m⟩ (z.touch k) := Storage.loadStep rfl (by simp)
  have atKey : z.current k = st.current k := by simp [z,u,Storage.State.store,k,slotOf]
  have lp := provideLP i e (z.touch k) (z.current k) k m
  rw [atKey,Nat.add_comm _ (st.current k),Nat.mod_eq_of_lt units] at lp
  rw [atKey] at load
  have three := (((two.trans slot).trans load).trans lp).trans (Storage.writeStep rfl w (by simp))
  exact three.trans (logProvide i e _ w t a b)

def removeFee (x y s a b lp t : Nat) :=
  let v := packedReserves (x-a) (y-b)
  let u := st.store e 0 v
  let z := u.store e 1 (s-t)
  let start := ((Meter.fixed 46).seq (.put st e 0 v)).seq (.fixed 15)
  let supply := (start.seq (.put u e 1 (s-t))).seq (.fixed 20)
  (supply.seq (.put z e (slotOf e.caller) (lp-t))).seq (.fixed (10 + 1893 + 4))

def removed (x y s a b lp t : Nat) :=
  let v := packedReserves (x-a) (y-b)
  let after := ((st.store e 0 v).store e 1 (s-t)).store e (slotOf e.caller) (lp-t)
  appendLog after (removeLog e.self e.caller t a b)

def removeStart (x y s a b lp : Nat) := EVM.Frame.mk 1321 [b,a,packedReserves x y,s,lp]
  (write 32 1 ++ write 32 e.caller ++ write 32 b)

def removeEnd (a b : Nat) := EVM.Frame.mk 1400 [0,0] (removeMem (arg i 4) a b)

theorem remove (w : e.static = false) (addr : e.caller < 2^160)
    (hx : x < 2^128) (hy : y < 2^128) (left : a ≤ x) (right : b ≤ y)
    (total : arg i 4 ≤ s) (units : arg i 4 ≤ lp) (hs : s < modulus) (hlp : lp < modulus) :
    Storage.Measured code i e (removeStart e x y s a b lp) st (removeFee e st x y s a b lp (arg i 4))
      (removeEnd i a b) (removed e st x y s a b lp (arg i 4)) := by
  let t := arg i 4
  let m := removeMem t a b
  let u := st.store e 0 (packedReserves (x-a) (y-b))
  let z := u.store e 1 (s-t)
  have data := removeData i e st b a (packedReserves x y) s lp e.caller
  rw [combine (Nat.lt_of_le_of_lt left hx) (Nat.lt_of_le_of_lt right hy),
    subReserves hx hy left right] at data
  have one := data.trans (Storage.writeStep rfl w (by simp))
  have supply := removeSupply i e u s lp m
  unfold arg at total units
  rw [deduct hs total] at supply
  have two := (one.trans supply).trans (Storage.writeStep rfl w (by simp))
  have shares := removeLP i e z lp m
  rw [key e.caller addr,deduct hlp units] at shares
  have three := (two.trans shares).trans (Storage.writeStep rfl w (by simp))
  exact three.trans (logRemove i e _ w t a b)

end FormalEVM.Liquidity.Commit
