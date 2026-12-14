import FormalEVM.Stable.Financed
import FormalEVM.Stable.Lock

namespace FormalEVM.Stable
open World World.Execution

namespace Transfer
def Admitted (t : Transfer) (s u : DSL.State) (events : List DSL.Effect) : Prop :=
  DSL.Examples.Token.admits (Token.method t.packet.method).name
    {args := t.packet.args,sender := 257,read := s} [] {result := .success 1,trace := events} u

/-- The effect list used in the token's DSL proof is linked to the precise
    prefix and suffix of the global EVM log. The representation is for
    the final journal after all payments, even for the first transfer. -/
structure Payment (k : Token.Scope) (s u : DSL.State) (p : Process)
    (before after final : State) (events : List DSL.Effect) (t : Transfer) : Prop where
  child : Child s (Token.method t.packet.method).name t.packet.args u
  admit : t.Admitted s u events
  rep : Token.Represents k (project final t.target) u
  trace : Token.Trace (context before (t.site.child p)) (project before t.target)
    events after.ledger.state.logs

end Transfer

namespace Batch

def n (p : Process) := Token.arg (Pure.input p.env) 4

def a (p : Process) := seedA p.env.sender p.env.owner (n p)
def b (p : Process) := seedB p.env.sender p.env.owner (n p)
def c (p : Process) := seedC p.env.sender p.env.owner (n p)

def debit (p : Process) (asset : Address) (m : Bytes) :=
  collect p.env.sender p.env.owner asset (n p) m
def credit (p : Process) (asset : Address) (dy : Nat) (m : Bytes) :=
  send p.env.sender p.env.owner asset (n p) dy m

structure Kept (targets : List Address) (frame : EVM.Frame) (p q : Process) : Prop where
  code : q.journal.ledger.code = p.journal.ledger.code
  env : q.env = {p.env with gas := q.env.gas}
  original : q.journal.ledger.state.original = p.journal.ledger.state.original
  depth : q.journal.depth = p.journal.depth
  balance : q.journal.ledger.balance = p.journal.ledger.balance
  others : ∀ addr, addr ∉ targets →
    q.journal.ledger.state.current addr = p.journal.ledger.state.current addr ∧
    q.journal.warmSlot addr = p.journal.warmSlot addr
  pool : q.journal.ledger.state.current p.env.owner = p.journal.ledger.state.current p.env.owner ∧
    q.journal.warmSlot p.env.owner = p.journal.warmSlot p.env.owner
  lock : q.journal.ledger.state.transient p.env.owner 0 = 1
  transient : q.journal.ledger.state.transient =
    (writeTransient p.journal p.env.owner 0 1).ledger.state.transient
  cpu : q.cpu = frame
  data : q.returnData = EVM.write 32 1

structure SeedPaid (ka kb kc : Token.Scope) (sa sb sc : DSL.State) (p q : Process) : Prop where
  kept : Kept [30,40,50] (c p).done p q
  mutable : p.env.readOnly = false
  gas : q.env.gas ≤ p.env.gas
  payments : ∃ u v w ea eb ec mid mid2,
    (a p).Payment ka sa u p p.journal mid q.journal ea ∧
    (b p).Payment kb sb v p mid mid2 q.journal eb ∧
    (c p).Payment kc sc w p mid2 q.journal q.journal ec

structure SwapPaid (ka kb : Token.Scope) (sa sb : DSL.State) (p q : Process)
    (src dst : Address) (dy : Nat) (m : Bytes) : Prop where
  kept : Kept [src,dst] (credit p dst dy m).done p q
  mutable : p.env.readOnly = false
  gas : q.env.gas ≤ p.env.gas
  payments : ∃ u v ea eb mid,
    (debit p src m).Payment ka sa u p p.journal mid q.journal ea ∧
    (credit p dst dy m).Payment kb sb v p mid q.journal q.journal eb

structure Scratch (src dst : Address) (dy : Nat) (m : Bytes) : Prop where
  size : 384 ≤ m.length
  aligned : m.length % 32 = 0
  input : EVM.read 32 (m.drop 128) = src.val
  output : EVM.read 32 (m.drop 160) = dst.val
  amount : EVM.read 32 (m.drop 288) = dy

end Batch
end FormalEVM.Stable
