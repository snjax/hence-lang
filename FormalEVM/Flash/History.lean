import FormalEVM.Flash.Continuity
import FormalEVM.World.Series

namespace FormalEVM.Flash
open World World.Execution
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

structure System where
  lender : DSL.State
  token : DSL.State

def System.next (z : System) (n : Nat) (w : DSL.State) : System :=
  ⟨Loan.accrue z.lender n,w⟩

structure Linked (k : Token.Scope) (j : State) (z : System) : Prop where
  lender : j.ledger.code 256 = code
  borrower : j.ledger.code borrowerSite = Client.code
  asset : Loan.Asset k z.token j
  keys : Client.Layout k
  idle : j.ledger.state.transient 256 0 = 0
  rep : Client.funds j = View.fees z.lender
  bound : View.fees z.lender < EVM.modulus

/-- Unrestricted input to the borrower. For the lender we require only
    that an admissible loan request names the configured borrower. -/
inductive Supported (f : Frame) : Prop
  | lender (owner : f.owner = 256) (target : f.codeAt = 256)
      (recipient : Allowed 0 f .loan → arg (Pure.input f) 4 = borrowerId)
  | borrower (owner : f.owner = borrowerSite) (target : f.codeAt = borrowerSite)

inductive Step (k : Token.Scope) (j : State) (z : System) (f : Frame) (r : Outcome) :
    System → Prop
  | refused (failed : r.exit.success = false) (restored : r.pending = j) :
      Step k j z f r z
  | view (ok : Allowed (phaseWord j f) f .fees) (spec : View.Spec j f z.lender)
      (same : r.pending.ledger = j.ledger) : Step k j z f r z
  | loan {w} (ok : Allowed (phaseWord j f) f .loan) (recipient : arg (Pure.input f) 4 = borrowerId)
      (proof : Settled k z.token z.lender j f (arg (Pure.input f) 36) w r) :
      Step k j z f r (z.next (arg (Pure.input f) 36) w)

variable {k : Token.Scope} {j : State} {z : System} {f : Frame}

theorem Linked.opening (h : Linked k j z) (o : Opening) : Linked k (o.enter j) z :=
  ⟨h.lender,h.borrower,h.asset.move rfl rfl,h.keys,rfl,h.rep,h.bound⟩

private theorem Linked.rebase (h : Linked k j z) {l : State} (same : l.ledger = j.ledger) :
    Linked k l z := by
  refine ⟨?_,?_,h.asset.move ?_ ?_,h.keys,?_,?_,h.bound⟩
  all_goals try unfold Client.funds
  all_goals rw [same]
  all_goals first | exact h.lender | exact h.borrower | exact h.idle | exact h.rep

private theorem Linked.settle (h : Linked k j z) {n : Nat} {w : DSL.State} {r : Outcome}
    (owner : f.owner = 256) (target : f.codeAt = 256)
    (done : Settled k z.token z.lender j f n w r) : Linked k r.pending (z.next n w) := by
  have profile : Client.Profile k j f := ⟨owner,target,h.borrower,h.keys⟩
  have installed := done.checked.kept profile
  have post := done.rep.1
  have idle := done.checked.idle
  unfold phaseWord at idle
  rw [owner] at post idle
  exact ⟨by rw [installed,h.lender],by rw [installed,h.borrower],
    done.checked.asset,h.keys,idle,post,done.rep.2⟩

theorem single (h : Linked k j z) (allowed : Supported f) :
    ∃ r t, run j f = some r ∧ Step k j z f r t ∧ Linked k r.pending t := by
  have failed (stop : RolledBack j f) :
      ∃ r t, run j f = some r ∧ Step k j z f r t ∧ Linked k r.pending t := by
    obtain ⟨r,ran,same,no⟩ := stop
    exact ⟨r,z,ran,.refused no same,by rw [same]; exact h⟩
  cases allowed with
  | borrower owner target =>
    apply failed
    exact Client.inactiveAt (by rw [target]; exact borrowerNative) (by rw [target,h.borrower])
      h.lender (fun active => active.2.1 h.idle)
  | lender owner target recipient =>
    have native : Calls.precompile f.codeAt = false := by rw [target];rfl
    have installed : j.ledger.code f.codeAt = code := by rw [target,h.lender]
    have rep : View.Matches j f z.lender := by
      unfold View.Matches
      rw [owner]
      exact ⟨h.rep,h.bound⟩
    have idle : phaseWord j f = 0 := by rw [phaseWord,owner,h.idle]
    by_cases matching : ∃ m, Allowed (phaseWord j f) f m
    · obtain ⟨m,ok⟩ := matching
      cases m with
      | fees =>
        have spec := implements.fees native installed rep ok
        exact ⟨_,_,spec.2.1,.view ok spec spec.2.2,h.rebase spec.2.2⟩
      | repay => exact (ok.2.1.1 idle).elim
      | loan =>
        have addr := recipient (by rw [← idle]; exact ok)
        have spec := loanChecked ⟨owner,target,h.borrower,h.keys⟩ installed ok h.asset rep addr rfl
        rcases spec.exec with stop|⟨r,w,ran,done⟩
        · exact failed stop
        exact ⟨_,_,ran,.loan ok addr done,h.settle owner target done⟩
    exact failed (implements.denied native installed (fun m ok => matching ⟨m,ok⟩)).rollback

theorem history {calls : List Invocation} (h : Linked k j z)
    (ok : ∀ i ∈ calls, Supported i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j z receipts final last ∧ Linked k final last :=
  explainSeries Linked.opening single h ok

end FormalEVM.Flash
