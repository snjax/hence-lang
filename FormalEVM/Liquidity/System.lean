import FormalEVM.Liquidity.Custody
import FormalEVM.Liquidity.View
import FormalEVM.V1.Quote
import FormalEVM.Token.External

namespace FormalEVM.Liquidity
open World World.Execution World.Calls
open DSL.Examples.V1 (Direction)
set_option maxRecDepth 12000

/-- Three mathematical states, one journal. The scope describes which
    logical cells are observable in each token's hashed key space. -/
structure System where
  pool : DSL.State
  left : DSL.State
  right : DSL.State

structure Scopes where
  left : Token.Scope
  right : Token.Scope

structure Linked (k : Scopes) (j : State) (z : System) : Prop where
  installed : j.ledger.code 256 = code
  assetA : j.ledger.code 30 = Token.code
  assetB : j.ledger.code 40 = Token.code
  pool : Represents (project j 256) z.pool
  left : Token.Represents k.left (project j 30) z.left
  right : Token.Represents k.right (project j 40) z.right
  valid : Custody z.pool z.left z.right

structure Footprint (keys : Token.Scope) (sender : Nat) : Prop where
  balances : Token.Move.Layout keys sender 256
  approval : keys (.allowance sender 256)
  separate : Token.Apart keys (.allowance sender 256)

structure Tracked (k : Scopes) (sender : Nat) : Prop where
  left : Footprint k.left sender
  right : Footprint k.right sender

structure AtPool (f : Frame) : Prop where
  owner : f.owner = 256
  target : f.codeAt = 256

variable {k : Scopes} {j : State} {f : Frame} {z : System}

theorem AtPool.native (h : AtPool f) : precompile f.codeAt = false := by
  rw [h.target]; decide

theorem AtPool.fixed (h : AtPool f) : f.owner.val = 256 := by rw [h.owner]; rfl

theorem Linked.rep (h : Linked k j z) (atPool : AtPool f) :
    Represents (project j f.owner) z.pool := by rw [atPool.owner]; exact h.pool

theorem Linked.image (h : Linked k j z) (atPool : AtPool f) :
    j.ledger.code f.codeAt = code := by rw [atPool.target]; exact h.installed

theorem Linked.reserves (h : Linked k j z) (atPool : AtPool f) (d : Direction) :
    j.ledger.state.current f.owner 0 = V1.Quote.reserves d (z.pool d.input) (z.pool d.output) := by
  cases d <;> exact (h.rep atPool).reserves

theorem Linked.bounds (h : Linked k j z) : Bounds z.pool :=
  ⟨h.valid.pool.valid,h.valid.bounds.1,h.valid.bounds.2,h.valid.limit⟩

end FormalEVM.Liquidity
