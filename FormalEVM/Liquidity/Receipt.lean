import FormalEVM.Liquidity.Bridge

namespace FormalEVM.Liquidity.Job
open World World.Execution DSL.Examples.Liquidity
open DSL.Examples.V1 (replies)
open Vault (held)
set_option maxRecDepth 12000
set_option maxHeartbeats 350000

/-- The same two child executions determine payments, balances, observation
    order and token logs. The final EVM step appends exactly the DSL event. -/
structure Receipt (t : Job) (k : Scopes) (z : System) (p : Process) (a b : Outcome)
    (sa sb : DSL.State) (r : Outcome) : Prop where
  spec : ∀ out next, Admits t.api p.env z.pool replies out next ↔
    out = (t.plan p.env z.pool).toOutcome ∧ next = t.post p.env z.pool
  returned : ∃ n, (t.plan p.env z.pool).toOutcome.result = .success n ∧
    V1.Returned (method t.api).output n (t.answer p.env z.pool)
  exit : r.exit = .returned (t.answer p.env z.pool)
  payments : t.paid k z p a b
  tokens : t.children k z p a b sa sb
  committed : Committed (t.plan p.env z.pool).toOutcome z.left z.right sa sb
  linked : Linked k r.pending ⟨t.post p.env z.pool,sa,sb⟩
  released : Free r.pending p.env
  surplusA : held 256 sa - X (t.post p.env z.pool) = held 256 z.left - X z.pool
  surplusB : held 256 sb - Y (t.post p.env z.pool) = held 256 z.right - Y z.pool
  seen : let o := t.order p.env z.pool
         r.observed = p.observations ++ [(o.first p).observation (o.startA p) a,
           (o.second p).observation (o.startB p a) b]
  emitted : ∃ event log, (t.plan p.env z.pool).toOutcome.logs = [log] ∧
    Commit.Emits p.env.owner.val log event ∧
    r.pending.ledger.state.logs = (t.finish z p a b).journal.ledger.state.logs ++ [event]
  execution : (t.operation p.env z.pool).Receipt z.pool (t.routed (t.finish z p a b)) r

variable {k : Scopes} {t : Job} {p q : Process} {z : System} {f : Frame}
  {a b : Outcome} {s sa sb : DSL.State}

def success (t : Job) (k : Scopes) (z : System) (p : Process) (r : Outcome) : Prop :=
  ∃ a b sa sb, t.Receipt k z p a b sa sb r

theorem afterCalls (h : Linked k p.journal z) (loc : AtPool p.env) (ok : t.allowed p.env z.pool)
    (yes : t.paid k z p a b) (eq : q = t.finish z p a b) (entry : State) :
    (q.env.gas < finalBudget ∧ Abort q) ∨
      ∃ r, eval entry q = some r ∧ t.success k z p r := by
  obtain ⟨sa,sb,child⟩ := yes.effects loc
  have kept : (t.order p.env z.pool).Kept p q := eq.symm ▸ Order.Paid.unchanged yes loc.fixed
  have state : Settled k q z.pool sa sb := eq.symm ▸ child.settled yes h loc
  obtain ⟨valid,ha,hb⟩ := child.custody h loc (agrees h.bounds loc.fixed ok)
  let op := t.operation p.env z.pool
  have step := route kept state.installed
  have bound := t.routeBound
  by_cases short : q.env.gas < t.routeCost
  · exact .inl ⟨by unfold finalBudget; omega,Abort.exception (step.low short)⟩
  have path := step.path (Nat.le_of_not_gt short)
  let u := t.routed q
  have ready : u.cpu = op.start z.pool (context u.journal u.env) := frame kept loc
  have guard : op.Valid z.pool u.env := safe (q := q) h.bounds ok valid kept.env
  rcases op.resolve (p := u) state.pool state.installed state.mutable ready guard entry with
    ⟨fail,low⟩ | ⟨r,go,w⟩
  · have paid : u.env.gas = q.env.gas - t.routeCost := step.gas
    refine .inl ⟨by unfold finalBudget; omega,Abort.prev (Abort.exception (fun j => ?_)) path⟩
    have exec := op.execute (p := u) state.pool state.installed state.mutable ready guard
    have small : u.env.gas < (op.meter z.pool u).need := by
      apply Nat.lt_of_not_ge
      intro enough
      have high := Nat.not_lt_of_ge enough
      rw [exec,V1.Commit.receipt,ite_eq_right high] at fail
      cases (congrArg (fun out : Outcome => out.exit) (Option.some.inj fail))
    rw [exec,V1.Commit.receipt,ite_eq_left small]
  have owner : q.env.owner = p.env.owner := by rw [kept.env]
  have caller : q.env.sender.val = p.env.sender.val := by rw [kept.env]
  have next : op.post z.pool q.env.sender.val = t.post p.env z.pool := by rw [caller]; exact stored ..
  refine .inr ⟨r,path _ _ go,a,b,sa,sb,specification h loc ok (Order.Paid.mutable yes),answerABI h ok,
    w.returned.trans (congrArg Exit.returned (output ..)),yes,child,child.committed loc,?_,?_,ha,hb,?_,?_,?_⟩
  · rw [←next]
    exact w.linked ⟨state.atPool.owner,state.atPool.target⟩ state.installed state.assetA state.assetB state.left state.right
      (next.symm ▸ valid)
  · unfold Free
    rw [←owner]
    exact w.free
  · exact w.observed.trans ((congrArg (fun r : Process => r.observations) eq).trans (Order.Paid.observations yes))
  · refine ⟨op.event z.pool q.env.owner.val q.env.sender.val,_,logs t z.pool p.env,?_,?_⟩
    · rw [←owner,←caller]
      exact w.schema
    · rw [←eq]
      exact w.events
  · rw [←eq]; exact w

end FormalEVM.Liquidity.Job
