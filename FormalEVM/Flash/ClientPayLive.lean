import FormalEVM.Flash.RepayLive
import FormalEVM.Flash.Client

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 580000

variable {k : Token.Scope} {s t : DSL.State} {z : Nat}
  {p : Process} {c : Route}

theorem Route.chargeBound (c : Route) : c.charge ≤ 16 := by cases c <;> simp [Route.charge]

theorem Route.feeBound (c : Route) (p : Process) : c.fee p ≤ 2600 := by
  unfold fee
  split <;> decide

theorem Route.enter (c : Route) (p : Process) (installed : image p = code)
    (room : p.journal.depth+1 ≤ 1024) (funded : 2600 ≤ p.env.gas) :
    beginCall (c.atCall p) = .entered (c.ticket p) := by
  have fee := c.feeBound p
  rw [c.begin p installed,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem Route.spent (c : Route) (p : Process) (r : Outcome) (bound : Nat)
    (used : (c.child p).gas ≤ r.gasLeft + bound) :
    p.env.gas ≤ (resume (c.ticket p) r).env.gas + (2600 + bound) := by
  have fee := c.feeBound p
  change c.offer p ≤ _ at used
  change p.env.gas ≤ p.env.gas - c.fee p - c.offer p + r.gasLeft + (2600 + bound)
  omega

variable [ClientSite]

theorem probeLive (h : Ready k s z p) (room : p.journal.depth+1 ≤ 1024)
    (funded : 3000 ≤ p.env.gas) :
    ∃ q, Probed k s z p q ∧ p.env.gas ≤ q.env.gas + 2791 := by
  have entered := probe.enter p h.program room (by omega)
  have fee := probe.feeBound p
  have child : 178 ≤ (probe.child p).gas := by
    change 178 ≤ probe.offer p
    unfold Route.offer Route.budget forwarded
    omega
  have active : phaseWord (probe.ticket p).entry (probe.child p) ≠ 0 := by
    rw [h.lock]; exact borrowerNZ
  let r : Outcome := ⟨(probe.ticket p).entry,.reverted [],(probe.child p).gas-178,[]⟩
  have ran : run (probe.ticket p).entry (probe.child p) = some r :=
    noReadFunded (by rfl) (h.lender probe) active (read p) child
  let q := resume (probe.ticket p) r
  have path := Path.enter entered ran (metered ran)
  have ready : Ready k s z q := h.probeReturned rfl
  have left : p.env.gas ≤ q.env.gas + (2600 + 178) :=
    probe.spent p r 178 (by change _ ≤ (probe.child p).gas-178+178; omega)
  have after := (probe.branchStraight q ready.program rfl).path (by change 13 ≤ q.env.gas; omega)
  refine ⟨probe.proceed q,⟨path.trans after,ready.advance _ _,rfl,rfl,probe.stopped p r rfl,
    fun _ => ⟨r,ran,rfl,rfl,rfl,rfl⟩⟩,?_⟩
  change p.env.gas ≤ q.env.gas - 13 + 2791
  omega

theorem payLive (h : Ready k s z p) (layout : Layout k) (collect : c.pays = true)
    (fits : c.amount < EVM.modulus) (room : p.journal.depth+2 ≤ 1024)
    (child : V1.Child s "transferFrom" [borrowerId,256,c.amount] t) (funded : 43000 ≤ p.env.gas) :
    ∃ q, Paid k s t z c p q ∧ p.env.gas ≤ q.env.gas + 41616 ∧
      q.journal.depth = p.journal.depth := by
  have entered := c.enter p h.program (by omega) (by omega)
  have fee := c.feeBound p
  have enough : Repay.reserve ≤ (c.child p).gas := by
    change 39000 ≤ c.offer p
    unfold Route.offer Route.budget forwarded
    omega
  have space : (c.ticket p).entry.depth+1 ≤ 1024 := by
    rw [c.entry]
    exact room
  have decoded := Route.payArg collect fits p
  have model : V1.Child s "transferFrom"
      [(c.child p).sender.val,256,arg (Pure.input (c.child p)) 4] t := by
    rw [decoded,show (c.child p).sender = borrowerSite from h.owner]
    exact child
  obtain ⟨r,a,logs,ran,done,bound⟩ := Repay.live (by rfl) (h.lender c) rfl
    (h.allow collect) (h.enable layout c) space model enough
  let q := resume (c.ticket p) r
  have path := Path.enter entered ran (metered ran)
  have yes : r.exit.success = true := by rw [done.exit]; rfl
  have ready : Ready k t z q := h.returned done
  have left : p.env.gas ≤ q.env.gas + (2600 + 39000) := c.spent p r 39000 bound
  have charge := c.chargeBound
  have after := (c.branchStraight q ready.program (by
    rw [collect]; exact (c.resumed p r).trans (by rw [yes]))).path (by omega)
  refine ⟨c.proceed q,⟨path.trans after,ready.advance _ _,rfl,rfl,by omega,decoded,
    r,a,logs,ran,done,c.passed p r yes,?_⟩,?_,rfl⟩
  · change _ ++ (⟨c.kind,c.child p,r.exit,r.gasLeft⟩ :: r.observed) = _
    rw [Route.kind,collect,ite_eq_left rfl]
    rfl
  · change p.env.gas ≤ q.env.gas - c.charge + 41616
    omega

end FormalEVM.Flash.Client
