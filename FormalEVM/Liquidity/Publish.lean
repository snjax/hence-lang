import FormalEVM.Liquidity.Resolve
import FormalEVM.Liquidity.System
import FormalEVM.Liquidity.Entry

namespace FormalEVM.Liquidity.Commit.Operation.Receipt
open World World.Execution

variable {o : Operation} {s a b : DSL.State} {p : Process} {out : Outcome}
variable {k : Scopes}

theorem released (h : o.Receipt s p out) : Free out.pending p.env := h.free

theorem gas_le (h : o.Receipt s p out) : out.gasLeft ≤ p.env.gas := by
  rw [h.gas]; exact Nat.sub_le ..

theorem code (h : o.Receipt s p out) : out.pending.ledger.code = p.journal.ledger.code := by
  rw [h.exactPatch]; rfl

theorem funds (h : o.Receipt s p out) : out.pending.ledger.balance = p.journal.ledger.balance := by
  rw [h.exactPatch]; rfl

theorem nonces (h : o.Receipt s p out) : out.pending.ledger.nonce = p.journal.ledger.nonce := by
  rw [h.exactPatch]; rfl

theorem checkpoint (h : o.Receipt s p out) :
    out.pending.ledger.state.original = p.journal.ledger.state.original := by
  rw [h.exactPatch]; rfl

theorem depth (h : o.Receipt s p out) : out.pending.depth = p.journal.depth := by
  rw [h.exactPatch]; rfl

theorem seen (h : o.Receipt s p out) : out.pending.warm = p.journal.warm := by
  rw [h.exactPatch]; rfl

theorem transient (h : o.Receipt s p out) :
    out.pending.ledger.state.transient = (writeTransient p.journal p.env.owner 0 0).ledger.state.transient := by
  rw [h.exactPatch]; rfl

theorem events_at (h : o.Receipt s p out) (atPool : AtPool p.env) :
    out.pending.ledger.state.logs = p.journal.ledger.state.logs ++
      [o.event s 256 p.env.sender.val] := by rw [h.events,atPool.fixed]

theorem schema_at (h : o.Receipt s p out) (atPool : AtPool p.env) :
    Emits 256 (o.log s p.env.sender.val) (o.event s 256 p.env.sender.val) := by
  have result := h.schema
  rw [atPool.fixed] at result
  exact result

theorem model_at (h : o.Receipt s p out) (atPool : AtPool p.env) :
    Represents (project out.pending 256) (o.post s p.env.sender.val) := by
  rw [← atPool.owner]; exact h.model

theorem token (h : o.Receipt s p out) {scope : Token.Scope} {who : Address}
    (other : who ≠ p.env.owner) (old : Token.Represents scope (project p.journal who) a) :
    Token.Represents scope (project out.pending who) a := by
  intro cell key
  exact (congrFun (h.preserved other).1 cell.slot).trans (old cell key)

/-- Feed in the two post-call token representations. The pool model and
    code identity apply to the final unlocked journal, including the case
    of an LP balance stored at an arbitrary address in the supply scope. -/
theorem linked (h : o.Receipt s p out) (atPool : AtPool p.env)
    (installed : image p = Liquidity.code)
    (assetA : p.journal.ledger.code 30 = Token.code)
    (assetB : p.journal.ledger.code 40 = Token.code)
    (left : Token.Represents k.left (project p.journal 30) a)
    (right : Token.Represents k.right (project p.journal 40) b)
    (valid : Custody (o.post s p.env.sender.val) a b) :
    Linked k out.pending ⟨o.post s p.env.sender.val,a,b⟩ := by
  rw [image,atPool.target] at installed
  refine ⟨by rw [h.code]; exact installed,by rw [h.code]; exact assetA,
    by rw [h.code]; exact assetB,h.model_at atPool,?_,?_,valid⟩
  · exact h.token (by rw [atPool.owner]; decide) left
  · exact h.token (by rw [atPool.owner]; decide) right

end FormalEVM.Liquidity.Commit.Operation.Receipt
