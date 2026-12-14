import PoolBytes
import PoolPath
import PoolDispatch
import FormalEVM.V1.View

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1.View (Query)
open FormalEVM.V1 (Decodes fee body StorageRep)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s : State} {m : DSL.State} {st : Storage.State} {n : Nat}

private theorem region (i : Input) (q : Query) :
    Slots.Region V1.code i (body i q.method).pc (body i q.method).stack := by
  cases q with
  | a => exact Slots.Pool.at152 i
  | b => exact Slots.Pool.at134 i
  | shares => exact Slots.Pool.at108 i
  | units => exact Slots.Pool.at87 i (V1.arg i 4)

def viewCost (q : Query) (i : Input) (st : Storage.State) :=
  120 + fee q.method + q.cost i st

/-- All four views, from PC zero to the exact return word and warm slots.
    No positive lower bound on gas or assumption on unrelated state. -/
theorem views (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (free : (lock s).toNat = 0) (q : Query) (ok : Decodes q.method (Pure.input s))
    (mirror : Slots.Mirror s st) (rep : StorageRep st m) :
    Answer s (viewCost q (Pure.input s) st) (viewCost q (Pure.input s) st)
      (write 32 (q.value (Pure.input s) m)) (q.after (Pure.input s) st) (reference s n) := by
  obtain ⟨pc,pos,path⟩ := V1.View.reads (Pure.input s) (Slots.env s) rep q
  have dispatchOk := decoded initial budget free ok
  have ready := dispatchOk.access mirror (by cases q <;> exact Nat.zero_le _)
  have reached := ready.more (region _ q) path
  exact reached.finish (by rcases pos with rfl|rfl <;> rfl)
    (V1.View.last _ _ _ pos)

end FormalEVM.Bridge.ERC20.Pool
