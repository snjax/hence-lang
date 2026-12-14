import FormalEVM.Liquidity.Commit
import FormalEVM.V1.CommitLive

namespace FormalEVM.Liquidity.Commit
open World World.Execution DSL.Examples.V1
open EVM.Storage (Meter)
open V1.Commit (receipt tradeStart tradeBound)

/-- A common upper bound on the remaining gas after the second token call.
    Each global store costs at most 22100. An LP load before a store spends
    at most 2100, but it also warms the key and reduces the store bound. -/
def reserve : Nat := 68388

section Meter
open EVM.Storage

private theorem readWithin (warm : Bool) : (Meter.fixed (sloadCost warm)).Within 2100 :=
  ⟨readBound warm,readBound warm⟩

private theorem warmWithin (st : EVM.Storage.State) (e : Env) (k v : Nat) :
    (Meter.put (st.touch k) e k v).Within 20000 := by
  have price := writeTouched st e k v
  exact ⟨price,Nat.max_le.mpr ⟨by decide,price⟩⟩

variable (e : Env) (st : EVM.Storage.State)

theorem seedBound (a b : Nat) :
    ((seedFee e st a b).seq (.fixed 100)).need ≤ reserve := by
  let v := V1.packedReserves a b
  let u := st.store e 0 v
  let z := u.store e 1 a
  have first := (Meter.fixedWithin 43).seq (Meter.putWithin st e 0 v)
  have second := (first.seq (Meter.fixedWithin 6)).seq (Meter.putWithin u e 1 a)
  have third := (second.seq (Meter.fixedWithin 8)).seq (Meter.putWithin z e (slotOf e.caller) a)
  exact Nat.le_trans ((third.seq (Meter.fixedWithin (10+1637+4))).seq (Meter.fixedWithin 100)).2
    (by decide)

theorem provideBound (x y s a b t : Nat) :
    ((provideFee e st x y s a b t).seq (.fixed 100)).need ≤ reserve := by
  let v := V1.packedReserves (x+a) (y+b)
  let k := slotOf e.caller
  let u := st.store e 0 v
  let z := u.store e 1 (s+t)
  have first := (Meter.fixedWithin 43).seq (Meter.putWithin st e 0 v)
  have second := (first.seq (Meter.fixedWithin 12)).seq (Meter.putWithin u e 1 (s+t))
  have load := (second.seq (Meter.fixedWithin 11)).seq (readWithin (z.warm k))
  have third := (load.seq (Meter.fixedWithin 12)).seq (warmWithin z e k (st.current k+t))
  exact Nat.le_trans ((third.seq (Meter.fixedWithin (10+1893+4))).seq (Meter.fixedWithin 100)).2
    (by decide)

theorem removeBound (x y s a b lp t : Nat) :
    ((removeFee e st x y s a b lp t).seq (.fixed 100)).need ≤ reserve := by
  let v := V1.packedReserves (x-a) (y-b)
  let u := st.store e 0 v
  let z := u.store e 1 (s-t)
  have first := (Meter.fixedWithin 46).seq (Meter.putWithin st e 0 v)
  have second := (first.seq (Meter.fixedWithin 15)).seq (Meter.putWithin u e 1 (s-t))
  have third := (second.seq (Meter.fixedWithin 20)).seq (Meter.putWithin z e (slotOf e.caller) (lp-t))
  exact ((third.seq (Meter.fixedWithin (10+1893+4))).seq (Meter.fixedWithin 100)).2

end Meter

private theorem receiptSuccess (p : Process) (m : Meter) (post : EVM.Storage.State)
    (data : EVM.Bytes) (entry : State) (small : m.need ≤ reserve) (funded : reserve ≤ p.env.gas) :
    (receipt p m post data entry).exit.success = true := by
  rw [receipt,ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans small funded))]
  rfl

variable {p : Process} {x y s a b lp dx dy : Nat} {d : Direction} {buy : Bool}

theorem seedLive (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = seedStart (Pure.input p.env) (context p.journal p.env))
    (a : arg (Pure.input p.env) 4 < 2^128) (b : arg (Pure.input p.env) 36 < 2^128)
    (funded : reserve ≤ p.env.gas) (entry : State) :
    ∃ r, eval entry p = some r ∧ r.exit.success = true := by
  refine ⟨_,seedExec installed w cpu a b entry,?_⟩
  exact receiptSuccess _ _ _ _ _ (seedBound _ _ _ _) funded

theorem provideLive (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = provideStart (context p.journal p.env) x y s a b)
    (left : x + a < 2^128) (right : y + b < 2^128)
    (total : s + arg (Pure.input p.env) 4 < EVM.modulus)
    (units : (project p.journal p.env.owner).current (slotOf p.env.sender.val) +
      arg (Pure.input p.env) 4 < EVM.modulus)
    (funded : reserve ≤ p.env.gas) (entry : State) :
    ∃ r, eval entry p = some r ∧ r.exit.success = true := by
  refine ⟨_,provideExec installed w cpu left right total units entry,?_⟩
  exact receiptSuccess _ _ _ _ _ (provideBound _ _ _ _ _ _ _ _) funded

theorem removeLive (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = removeStart (context p.journal p.env) x y s a b lp)
    (hx : x < 2^128) (hy : y < 2^128) (left : a ≤ x) (right : b ≤ y)
    (total : arg (Pure.input p.env) 4 ≤ s) (units : arg (Pure.input p.env) 4 ≤ lp)
    (hs : s < EVM.modulus) (hlp : lp < EVM.modulus)
    (funded : reserve ≤ p.env.gas) (entry : State) :
    ∃ r, eval entry p = some r ∧ r.exit.success = true := by
  refine ⟨_,removeExec installed w cpu hx hy left right total units hs hlp entry,?_⟩
  exact receiptSuccess _ _ _ _ _ (removeBound _ _ _ _ _ _ _ _ _) funded

theorem tradeLive (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = tradeStart (context p.journal p.env) d buy x y dx dy)
    (plus : x + dx < 2^128) (minus : dy ≤ y) (small : y - dy < 2^128)
    (funded : reserve ≤ p.env.gas) (entry : State) :
    ∃ r, eval entry p = some r ∧ r.exit.success = true := by
  refine ⟨_,tradeExec installed w cpu plus minus small entry,?_⟩
  exact receiptSuccess _ _ _ _ _ (Nat.le_trans (tradeBound _ _ _ _ _ _ _) (by decide)) funded

end FormalEVM.Liquidity.Commit
