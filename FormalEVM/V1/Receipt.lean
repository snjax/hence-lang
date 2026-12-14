import FormalEVM.V1.Publish
import FormalEVM.V1.CommitLive

namespace FormalEVM.V1.Job
open World World.Execution DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 240000

/-- Exact observable and persistent result of a state-changing operation.
    The payment witnesses tie the individual child effects and log prefix
    to the same two EVM invocations. -/
structure Receipt (t : Job) (k : Scopes) (z : System) (p : Process) (a b : Outcome)
    (sa sb : DSL.State) (r : Outcome) : Prop where
  spec : ∀ out next, Admits t.api p.env z.pool replies out next ↔
    out = (t.plan p.env z.pool).toOutcome ∧ next = t.post p.env z.pool
  returned : ∃ n, (t.plan p.env z.pool).toOutcome.result = .success n ∧
    Returned (method t.api).output n (t.answer p.env z.pool)
  exit : r.exit = .returned (t.answer p.env z.pool)
  payments : t.paid k z p a b
  tokens : t.children k z p a b sa sb
  committed : Committed (t.plan p.env z.pool).toOutcome z.left z.right sa sb
  linked : Linked k r.pending ⟨t.post p.env z.pool,sa,sb⟩
  released : Free r.pending p.env
  surplusA : held sa - t.post p.env z.pool (.scalar "reserveA") =
    held z.left - z.pool (.scalar "reserveA")
  surplusB : held sb - t.post p.env z.pool (.scalar "reserveB") =
    held z.right - z.pool (.scalar "reserveB")
  seen : let o := t.order p.env z.pool
         r.observed = p.observations ++ [(o.first p).observation (o.startA p) a,
           (o.second p).observation (o.startB p a) b]
  logs : ∃ logs, PoolLogs p.env.owner.val (t.plan p.env z.pool).toOutcome.logs logs ∧
    r.pending.ledger.state.logs = (t.finish z p a b).journal.ledger.state.logs ++ logs
  exactState : r.pending = Commit.publish (t.finish z p a b)
    (t.store p.env z.pool (t.finish z p a b))
  gas : let q := t.finish z p a b
        let meter := t.fee p.env z.pool q
        meter.need ≤ q.env.gas ∧ r.gasLeft = q.env.gas - meter.cost

variable {k : Scopes} {t : Job} {p q : Process} {z : System} {f : Frame}
  {a b : Outcome} {s sa sb : DSL.State}

def success (t : Job) (k : Scopes) (z : System) (p : Process) (r : Outcome) : Prop :=
  ∃ a b sa sb, t.Receipt k z p a b sa sb r


theorem fee_le (t : Job) (f : Frame) (s : DSL.State) (q : Process) :
    (t.fee f s q).need ≤ Commit.reserve := by
  cases t
  · exact Commit.seedBound _ _ _
  · exact Commit.tradeBound _ _ _ _ _ _ _

theorem finalized (h : Linked k p.journal z) (loc : AtPool p.env) (ok : t.allowed p.env z.pool)
    (yes : t.paid k z p a b) (proof : t.children k z p a b sa sb)
    (eq : q = t.finish z p a b) (funded : (t.fee p.env z.pool q).need ≤ q.env.gas) :
    t.Receipt k z p a b sa sb ⟨Commit.publish q (t.store p.env z.pool q),
      .returned (t.answer p.env z.pool), q.env.gas - (t.fee p.env z.pool q).cost, q.observations⟩ := by
  have kept : (t.order p.env z.pool).Kept p q := eq.symm ▸ Order.Paid.unchanged yes loc.fixed
  have state : Settled k q z.pool sa sb := eq.symm ▸ proof.settled yes h loc
  obtain ⟨valid,ha,hb⟩ := proof.custody yes h loc ok
  have owner : q.env.owner = p.env.owner := by rw [kept.env]
  refine ⟨specification h loc ok (Order.Paid.mutable yes),answerABI h ok,rfl,yes,proof,
    proof.committed loc,state.publish (storeRep kept.env state.pool valid) valid,?_,ha,hb,?_,?_,?_,?_⟩
  · unfold Free
    rw [←owner]
    exact free_publish q _
  · exact (congrArg (fun r : Process => r.observations) eq).trans (Order.Paid.observations yes)
  · rw [←eq]
    exact recorded h ok kept.env
  · rw [←eq]
  · rw [←eq]
    exact ⟨funded,rfl⟩

theorem afterCalls (h : Linked k p.journal z) (loc : AtPool p.env) (ok : t.allowed p.env z.pool)
    (yes : t.paid k z p a b) (eq : q = t.finish z p a b) (entry : State) :
    (q.env.gas < Commit.reserve ∧ Abort q) ∨
      ∃ r, eval entry q = some r ∧ t.success k z p r := by
  obtain ⟨sa,sb,child⟩ := yes.effects loc
  have kept : (t.order p.env z.pool).Kept p q := eq.symm ▸ Order.Paid.unchanged yes loc.fixed
  have state : Settled k q z.pool sa sb := eq.symm ▸ child.settled yes h loc
  have go := execution h ok kept state (child.custody yes h loc ok).1
  by_cases low : q.env.gas < (t.fee p.env z.pool q).need
  · refine Or.inl ⟨Nat.lt_of_lt_of_le low (fee_le _ _ _ _),Abort.exception (fun j => ?_)⟩
    rw [go,Commit.receipt,ite_eq_left low]
  · have run := go entry
    rw [Commit.receipt,ite_eq_right low] at run
    exact .inr ⟨_,run,a,b,sa,sb,finalized h loc ok yes child eq (Nat.le_of_not_gt low)⟩

end FormalEVM.V1.Job
