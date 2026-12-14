import FormalEVM.Stable.SeedCommitWorld
import FormalEVM.Stable.SeedCalls
import FormalEVM.Stable.Observed
import FormalEVM.Stable.System

namespace FormalEVM.Stable.Seed
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 15000
set_option maxHeartbeats 800000

def reserve := 114000 + SeedCommit.reserve

def Children (z : System) (p : Process) (u v w : DSL.State) : Prop :=
  Child (z.tokens 30) "transferFrom" [p.env.sender.val,257,Batch.n p * 10^12] u ∧
  Child (z.tokens 40) "transferFrom" [p.env.sender.val,257,Batch.n p] v ∧
  Child (z.tokens 50) "transferFrom" [p.env.sender.val,257,Batch.n p] w

/-- No wire-fit, bytecode execution or successful receipt is required of
    the caller here. The three DSL transitions imply representability. -/
def Funded (z : System) (p : Process) : Prop :=
  p.journal.depth+1 ≤ 1024 ∧ reserve ≤ p.env.gas ∧ ∃ u v w, Children z p u v w

def Payments (k : Scopes) (z : System) (p q : Process) (u v w : DSL.State) : Prop :=
  ∃ ea eb ec mid mid2,
    (Batch.a p).Payment (k 30) (z.tokens 30) u p p.journal mid q.journal ea ∧
    (Batch.b p).Payment (k 40) (z.tokens 40) v p mid mid2 q.journal eb ∧
    (Batch.c p).Payment (k 50) (z.tokens 50) w p mid2 q.journal q.journal ec

def Seen (k : Scopes) (z : System) (p q : Process) (obs : List Observation) : Prop :=
  ∃ qa qb oa ob oc,
    (Batch.a p).Record (k 30) (z.tokens 30) 92 (Batch.seedStart p) qa oa ∧
    (Batch.b p).Record (k 40) (z.tokens 40) 54 qa qb ob ∧
    (Batch.c p).Record (k 50) (z.tokens 50) 42 qb q oc ∧
    obs = p.observations ++ [oa,ob,oc]

def next (z : System) (p : Process) (u v w : DSL.State) : System :=
  ⟨seeded p.env.sender.val (Batch.n p),seededBooks z.tokens u v w⟩

structure Success (k : Scopes) (z : System) (p q : Process) (u v w : DSL.State)
    (r : Outcome) : Prop where
  spec : ∀ out after, DSL.Examples.Stable.admits "seed" (requestFor p.env z.pool)
    seedReplies out after ↔ out = (seedPlan p.env.sender.val (Batch.n p)).toOutcome ∧
      after = seeded p.env.sender.val (Batch.n p)
  exit : r.exit = .returned []
  paid : Batch.SeedPaid (k 30) (k 40) (k 50) (z.tokens 30) (z.tokens 40) (z.tokens 50) p q
  payments : Payments k z p q u v w
  children : Children z p u v w
  linked : Linked k r.pending (next z p u v w)
  released : Free r.pending p.env
  seen : Seen k z p q r.observed
  logs : r.pending.ledger.state.logs = q.journal.ledger.state.logs ++
    [seedLog p.env.owner.val p.env.sender.val (3 * (10^12 * Batch.n p))]
  exactState : r.pending = V1.Commit.publish q (SeedCommit.post q)
  gas : (SeedCommit.meter q).need ≤ q.env.gas ∧
    r.gasLeft = q.env.gas - (SeedCommit.meter q).cost

def Receipt (k : Scopes) (z : System) (p : Process) (r : Outcome) :=
  ∃ q u v w, Success k z p q u v w r

variable {k : Scopes} {z : System} {p q : Process}

theorem seen (h : Batch.SeedWitness (k 30) (k 40) (k 50)
    (z.tokens 30) (z.tokens 40) (z.tokens 50) p q) : Seen k z p q q.observations := by
  obtain ⟨qa,qb,one,two,three⟩ := h
  obtain ⟨oa,ra,sa⟩ := one.observed
  obtain ⟨ob,rb,sb⟩ := two.observed
  obtain ⟨oc,rc,sc⟩ := three.observed
  refine ⟨qa,qb,oa,ob,oc,ra,rb,rc,?_⟩
  rw [sc,sb,sa,List.append_assoc,List.append_assoc]; rfl

theorem childFits {s u : DSL.State} {sender n : Nat}
    (paid : Child s "transferFrom" [sender,257,n] u) : n < 2^256 := by
  obtain ⟨events,_,_,_,call⟩ := paid
  split at call
  · cases call.2.1
  next m found =>
    cases accepted : m.toSignature.accepts [sender,257,n] with
    | false => simp [DSL.Method.execute,accepted] at call
    | true =>
      obtain ⟨request,name,args⟩ := DSL.Examples.Token.Request.covers found accepted
      cases request <;> simp [DSL.Examples.Token.Request.args] at args
      next v => cases v <;> simp [DSL.Examples.Token.Query.args] at args
      next _ _ amount => rw [←args.2.2]; exact amount.isLt

theorem Funded.fits (h : Funded z p) : Batch.fits (Pure.input p.env) := by
  obtain ⟨_,_,_,_,_,child,_,_⟩ := h
  exact childFits child

end FormalEVM.Stable.Seed
