import FormalEVM.Stable.SwapPaid
import FormalEVM.Stable.SwapCommitWorld

namespace FormalEVM.Stable.Trade
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

def meter (q : Process) (d : Route) (s : DSL.State) (n v : Nat) :=
  (SwapCommit.meter (context q.journal q.env) (project q.journal q.env.owner) d.input d.output
    (cell (after d s n v) d.input) (cell (after d s n v) d.output)).seq (.fixed 106)

def storedState (q : Process) (d : Route) (s : DSL.State) (n v : Nat) :=
  store (context q.journal q.env) (project q.journal q.env.owner) d s n v

def nextState (z : System) (d : Route) (n v : Nat) (u w : DSL.State) : System :=
  ⟨after d z.pool n v,swapped z.tokens d u w⟩

structure Success (k : Scopes) (z : System) (d : Route) (p q : Process) (v : Nat)
    (m : EVM.Bytes) (u w : DSL.State) (out : Outcome) : Prop where
  spec : ∀ result t, DSL.Examples.Stable.admits d.name (message p.env z.pool) replies result t ↔
    result = (plan d p.env.sender.val (dx p.env) (d.y z.pool-v)).toOutcome ∧
    t = after d z.pool (dx p.env) v
  exit : out.exit = .returned (EVM.write 32 (Setup.output d z.pool v))
  paid : Paid k z d p q v m
  payments : Evidence k z d p q v m u w
  children : Transfers z d p.env v u w
  linked : Linked k out.pending (nextState z d (dx p.env) v u w)
  released : Free out.pending p.env
  seen : Seen k z d p q v m out.observed
  logs : out.pending.ledger.state.logs = q.journal.ledger.state.logs ++
    [swapLog p.env.owner.val p.env.sender.val d.input d.output (dx p.env)
      (Setup.output d z.pool v) (Setup.charge d z.pool v)]
  exactState : out.pending = V1.Commit.publish q (storedState q d z.pool (dx p.env) v)
  gas : (meter q d z.pool (dx p.env) v).need ≤ q.env.gas ∧
    out.gasLeft = q.env.gas - (meter q d z.pool (dx p.env) v).cost

def Receipt (k : Scopes) (z : System) (d : Route) (p : Process) (v : Nat)
    (m : EVM.Bytes) (out : Outcome) := ∃ q u w, Success k z d p q v m u w out

variable {k : Scopes} {z : System} {d : Route} {p q : Process} {r v dl : Nat} {tail : List Nat}
  {u w : DSL.State} {m : EVM.Bytes}

theorem commit (state : Settled k q z.pool (swapped z.tokens d u w))
    (ok : Custody (after d z.pool (dx p.env) v) (swapped z.tokens d u w))
    (price : Priced d z.pool (dx p.env) (minimum p.env) r v)
    (paid : Paid k z d p q v (mem d z.pool (dx p.env) v dl tail)) (entry : State) :
    eval entry q = some (V1.Commit.receipt q (meter q d z.pool (dx p.env) v)
      (storedState q d z.pool (dx p.env) v) (EVM.write 32 (Setup.output d z.pool v)) entry) := by
  unfold Paid at paid
  have cpu := paid.kept.cpu
  have sender : p.env.sender.val = q.env.sender.val := by rw [paid.kept.env]
  unfold mem Setup.memory at cpu
  rw [SwapCommit.start_credit,sender,storeX ok] at cpu
  have ran := SwapCommit.exec state.installed state.mutable cpu (bounds state.pool ok) entry
  rw [first state.pool ok,second state.pool ok price] at ran
  exact ran

theorem finalized (h : Linked k p.journal z) (other : p.env.sender.val ≠ 257)
    (rw : p.env.readOnly = false) (price : Priced d z.pool (dx p.env) (minimum p.env) r v)
    (paid : Paid k z d p q v m) (seen : Seen k z d p q v m q.observations)
    (evidence : Evidence k z d p q v m u w) (transfers : Transfers z d p.env v u w)
    (ok : Custody (after d z.pool (dx p.env) v) (swapped z.tokens d u w))
    (state : Settled k q z.pool (swapped z.tokens d u w))
    (enough : (meter q d z.pool (dx p.env) v).need ≤ q.env.gas) :
    Receipt k z d p v m
      ⟨V1.Commit.publish q (storedState q d z.pool (dx p.env) v),
      .returned (EVM.write 32 (Setup.output d z.pool v)),q.env.gas -
        (meter q d z.pool (dx p.env) v).cost,q.observations⟩ := by
  unfold Paid at paid
  have owner : p.env.owner = q.env.owner := by rw [paid.kept.env]
  have sender : p.env.sender.val = q.env.sender.val := by rw [paid.kept.env]
  refine ⟨q,u,w,?_,rfl,paid,evidence,transfers,state.publish (stored state.pool ok _) ok,
    ?_,seen,?_,rfl,enough,rfl⟩
  · intro result t
    rw [message,rw]
    exact price.admits_iff h.valid.valid.1 p.env.sender.isLt other
  · unfold Free
    rw [owner]
    exact free_publish q _
  · rw [owner,sender]; rfl

theorem resolve (h : Linked k p.journal z) (loc : AtPool p.env)
    (scope : Tracked k p.env.sender.val) (other : p.env.sender.val ≠ 257)
    (rw : p.env.readOnly = false) (price : Priced d z.pool (dx p.env) (minimum p.env) r v)
    (cpu : p.cpu = ⟨1129,[0,1],mem d z.pool (dx p.env) v dl tail⟩) (entry : State) :
    (V1.Abort p ∧ ¬ Funded z d p v) ∨ ∃ out, eval entry p = some out ∧
      Receipt k z d p v (mem d z.pool (dx p.env) v dl tail) out := by
  have scratch := Setup.routeMemory (i := Pure.input p.env) price
    (cell z.pool d.input) (cell z.pool d.output) dl tail
  rcases payments h loc scope rw price cpu scratch with fail|⟨q,path,paid,seen,limit⟩
  · exact .inl fail
  obtain ⟨u,w,evidence,transfers,ok,state⟩ := advanced h loc other price paid
  have done := commit state ok price paid
  by_cases low : q.env.gas < (meter q d z.pool (dx p.env) v).need
  · refine .inl ⟨(V1.Abort.exception ?_).prev path,?_⟩
    · intro j
      rw [done,V1.Commit.receipt,ite_eq_left low]
    · intro funded
      have b : (meter q d z.pool (dx p.env) v).need ≤ 47090 :=
        (SwapCommit.meterBound _ _ _ _ _ _).2
      have := limit funded
      omega
  · have last := done entry
    rw [V1.Commit.receipt,ite_eq_right low] at last
    exact .inr ⟨_,path _ _ last,finalized h other rw price paid seen evidence transfers ok state
      (Nat.le_of_not_gt low)⟩

end FormalEVM.Stable.Trade
