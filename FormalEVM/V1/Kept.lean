import FormalEVM.V1.Settlement

namespace FormalEVM.V1
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

namespace Site
variable {p : Process} {a : Outcome} {k : Token.Scope} {s : DSL.State} {c : Site}

theorem committed (c : Site) (p : Process) (yes : a.exit.success = true) :
    (c.after p a).journal = {a.pending with depth := p.journal.depth} := by
  change {a.finish (p.journal.touch c.target) with depth := p.journal.depth} = _
  rw [Attempt.finish,ite_eq_left yes]

def observation (c : Site) (p : Process) (a : Outcome) : Observation :=
  ⟨.call 0,c.child p,a.exit,a.gasLeft⟩

theorem Result.observations (h : c.Result k s p a) :
    (c.after p a).observations = p.observations ++ [c.observation p a] := by
  change p.observations ++ (c.observation p a :: a.observed) = _
  rw [h.summary.leaf]

theorem Result.balance (h : c.Result k s p a) (yes : a.exit.success = true) :
    (c.after p a).journal.ledger.balance = p.journal.ledger.balance := by
  rw [c.committed p yes]; exact h.unchanged.2.2.2.1

end Site

namespace Order

/-- The frame and all resources outside the two token accounts after settlement.
    The active lock survives both children. The two children can update the
    shared logs and refund counter. -/
structure Kept (o : Order) (p q : Process) : Prop where
  code : q.journal.ledger.code = p.journal.ledger.code
  env : q.env = {p.env with gas := q.env.gas}
  original : q.journal.ledger.state.original = p.journal.ledger.state.original
  depth : q.journal.depth = p.journal.depth
  balance : q.journal.ledger.balance = p.journal.ledger.balance
  others : ∀ addr, addr ≠ (o.first p).target → addr ≠ (o.second p).target →
    q.journal.ledger.state.current addr = p.journal.ledger.state.current addr ∧
    q.journal.warmSlot addr = p.journal.warmSlot addr
  pool : q.journal.ledger.state.current p.env.owner = p.journal.ledger.state.current p.env.owner ∧
    q.journal.warmSlot p.env.owner = p.journal.warmSlot p.env.owner
  lock : q.journal.ledger.state.transient p.env.owner 0 = 1
  transient : q.journal.ledger.state.transient =
    (writeTransient p.journal p.env.owner 0 1).ledger.state.transient
  cpu : q.cpu = (o.second p).doneFrame
  data : q.returnData = EVM.write 32 1

variable {o : Order} {p : Process} {a b : Outcome}
variable {ka kb : Token.Scope} {sa sb : DSL.State}

theorem distinctPool (good : o.valid) (pool : p.env.owner.val = 256) :
    p.env.owner ≠ (o.first p).target ∧ p.env.owner ≠ (o.second p).target := by
  have addr : p.env.owner = 256 := Fin.ext pool
  cases o with
  | seed =>
    change p.env.owner ≠ 30 ∧ p.env.owner ≠ 40
    rw [addr]; decide
  | trade dx dy x y asset mode =>
    change asset = 30 ∨ asset = 40 at good
    change p.env.owner ≠ Fin.ofNat _ asset ∧ p.env.owner ≠ Fin.ofNat _ (54 ^^^ asset)
    rw [addr]
    rcases good with rfl|rfl <;> decide

theorem Paid.observations (h : o.Paid ka kb sa sb p a b) :
    (o.finish p a b).observations = p.observations ++
      [(o.first p).observation (o.startA p) a,(o.second p).observation (o.startB p a) b] := by
  rw [finish,h.resultB.observations]
  have first : (o.startB p a).observations =
      p.observations ++ [(o.first p).observation (o.startA p) a] := h.resultA.observations
  rw [first,List.append_assoc]
  rfl

end Order
end FormalEVM.V1
