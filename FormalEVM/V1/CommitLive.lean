import FormalEVM.V1.CommitWorld
import FormalEVM.Proof.Fees

namespace FormalEVM.V1.Commit
open World World.Execution DSL.Examples.V1
open EVM.Storage (Meter)

/-- Three cold stores at their maximum price, fixed instructions, LOG2,
    and release of the lock. The trade block has just one store. -/
def reserve : Nat := 68102

private theorem seedBound (e : EVM.Storage.Env) (s : EVM.Storage.State) (v : Nat) :
    ((seedFee e s v).seq (.fixed 100)).need ≤ reserve := by
  have b := (Meter.fixedWithin 43).seq (Meter.putWithin s e 0 v)
  have c := (b.seq (Meter.fixedWithin 3)).seq (Meter.putWithin (s.store e 0 v) e 1 v)
  have d := (c.seq (Meter.fixedWithin 5)).seq
    (Meter.putWithin ((s.store e 0 v).store e 1 v) e 2 e.caller)
  exact ((d.seq (Meter.fixedWithin (10+1637+4))).seq (Meter.fixedWithin 100)).2

private theorem tradeBound (e : EVM.Storage.Env) (s : EVM.Storage.State)
    (d : Direction) (x y dx dy : Nat) :
    ((tradeFee e s d x y dx dy).seq (.fixed 118)).need ≤ reserve := by
  have b := (Meter.fixedWithin (23+2012+packCost d)).seq
    (Meter.putWithin s e 0 (Quote.reserves d (x+dx) (y-dy)))
  have cap := ((b.seq (Meter.fixedWithin 6)).seq (Meter.fixedWithin 118)).2
  exact Nat.le_trans cap (by cases d <;> decide)

private theorem receiptSuccess (p : Process) (m : Meter) (post : EVM.Storage.State)
    (data : EVM.Bytes) (entry : State) (small : m.need ≤ reserve) (funded : reserve ≤ p.env.gas) :
    (receipt p m post data entry).exit.success = true := by
  rw [receipt,ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans small funded))]
  rfl

variable {p : Process} {x y dx dy : Nat} {d : Direction} {buy : Bool}

theorem seedLive (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = seedStart (Pure.input p.env) (context p.journal p.env))
    (a : arg (Pure.input p.env) 4 < 2^128) (b : arg (Pure.input p.env) 36 < 2^128)
    (funded : reserve ≤ p.env.gas) (entry : State) :
    ∃ r, eval entry p = some r ∧ r.exit.success = true := by
  refine ⟨_,seedExec installed w cpu a b entry,?_⟩
  exact receiptSuccess _ _ _ _ _ (seedBound _ _ _) funded

theorem tradeLive (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = tradeStart (context p.journal p.env) d buy x y dx dy)
    (plus : x + dx < 2^128) (minus : dy ≤ y) (small : y - dy < 2^128)
    (funded : reserve ≤ p.env.gas) (entry : State) :
    ∃ r, eval entry p = some r ∧ r.exit.success = true := by
  refine ⟨_,tradeExec installed w cpu plus minus small entry,?_⟩
  exact receiptSuccess _ _ _ _ _ (tradeBound _ _ _ _ _ _ _) funded

end FormalEVM.V1.Commit
