import FormalEVM.Flash.History
import FormalEVM.World.ExecutionHistory

namespace FormalEVM.Flash
open World World.Execution World.Examples.Flash
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- A failed authorization cannot expose return data or invoke descendants.
    The entry journal includes the exact transaction-local lock. -/
def Silent (j : State) (f : Frame) (r : Outcome) :=
  r = ⟨j,.exception,0,[]⟩ ∨ ∃ paid ≤ f.gas, r = ⟨j,.reverted [],f.gas-paid,[]⟩

/-- The only recognized request under the callback lock. The binder for
    the key is the actual sender, so an out-of-range lock has no witness.
    The extracted DSL policy governs all active books and amounts. -/
def Repayment (j : State) (f : Frame) :=
  phaseWord j f = f.sender.val ∧ f.readOnly = false ∧ Decodes .repay (Pure.input f) ∧
  (f.owner = lender → ∀ n w,
    Phase.Permits (phase (principal f.sender n) w) (query f .repay) "flash")

structure Isolated (j : State) (f : Frame) (r : Outcome) : Prop where
  dispatch : f.codeAt = 256 → (∀ m, ¬ Allowed (phaseWord j f) f m) → Silent j f r
  authorized : f.codeAt = 256 → r.exit.success = true →
    ∃ m, Allowed (phaseWord j f) f m ∧ ∀ n, Allowed (phaseWord j f) f n → n = m
  locked : f.codeAt = 256 → phaseWord j f ≠ 0 → ¬ Repayment j f → Silent j f r
  closedGate : f.codeAt = 256 → phaseWord j f = closed → Silent j f r
  borrower : f.codeAt = 20 → ¬ Client.Authorized f → Silent j f r
  callback : f.codeAt = 20 → f.owner = 20 → r.exit.success = true →
    Client.Authorized f ∧ Active j f

variable {j : State} {f : Frame} {r : Outcome}

theorem Silent.failed (h : Silent j f r) :
    r.pending = j ∧ r.exit.success = false ∧ Calls.data r.exit = [] ∧ r.observed = [] := by
  rcases h with rfl | ⟨_,_,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem silent_of_refused (ran : Executed j f r) (denied : Refused j f) : Silent j f r := by
  rcases denied with out | ⟨paid,afford,out⟩
  · exact .inl (ran.eq_of_run out)
  exact .inr ⟨paid,afford,ran.eq_of_run out⟩

theorem repaymentOnly {m} (locked : phaseWord j f ≠ 0)
    (ok : Allowed (phaseWord j f) f m) : m = .repay ∧ Repayment j f := by
  cases m with
  | fees | loan => exact (locked ok.2.1).elim
  | repay =>
    have key : phaseWord j f = f.sender.val := ok.2.1.2.symm
    have nz : f.sender.val ≠ 0 := key ▸ locked
    refine ⟨rfl,key,ok.2.2.resolve_left (by decide),ok.1,?_⟩
    intro owner n w
    rw [key] at ok
    exact ((active_iff nz owner n w).mp ok).2

theorem Isolated.hidden (cert : Isolated j f r)
    (target : f.codeAt = 256) (locked : phaseWord j f ≠ 0)
    (view : f.readOnly = true ∨ Decodes .fees (Pure.input f) ∨
      Decodes .loan (Pure.input f) ∨ phaseWord j f ≠ f.sender.val) : Silent j f r := by
  apply cert.locked target locked
  intro repay
  rcases view with ro | fees | loan | wrong
  · exact Bool.false_ne_true (repay.2.1.symm.trans ro)
  · cases unique fees repay.2.2.1
  · cases unique loan repay.2.2.1
  · exact wrong repay.1

theorem isolated (pool : j.ledger.code 256 = code) (client : j.ledger.code 20 = Client.code)
    (ran : Executed j f r) : Isolated j f r := by
  have deny (target : f.codeAt = 256) (no : ∀ m, ¬ Allowed (phaseWord j f) f m) :
      Silent j f r :=
    silent_of_refused ran (implements.denied ran.supported (by rw [target,pool]) no)
  refine ⟨deny,?_,?_,?_,?_,?_⟩
  · intro target success
    by_cases ok : ∃ m, Allowed (phaseWord j f) f m
    · obtain ⟨m,allowed⟩ := ok
      exact ⟨m,allowed,fun _ other => unique other.1 allowed.1⟩
    have no := deny target (fun m accepted => ok ⟨m,accepted⟩)
    exact (Bool.false_ne_true (no.failed.2.1.symm.trans success)).elim
  · exact fun target locked no =>
      deny target fun _ ok => no (repaymentOnly locked ok).2
  · intro target off
    apply deny target
    rw [off]
    exact sealed f
  · exact fun target forged =>
      silent_of_refused ran (implements.blocked ran.supported (by rw [target,client]) forged)
  · intro target owner success
    have reject (no : RolledBack j f) : False := by
      obtain ⟨a,actual,_,failed⟩ := no
      rw [ran.eq_of_run actual] at success
      exact Bool.false_ne_true (failed.symm.trans success)
    cases implements.borrowerEntry ran.supported (by rw [target,client]) pool owner with
    | blocked _ no => exact (reject no.rollback).elim
    | inactive _ _ no => exact (reject no).elim
    | callback auth phase _ => exact ⟨auth,phase⟩

/-- Covers all completed executions in the shared world, including calls
    from arbitrary contracts and calls nested inside an eventual revert.
    No resource, state representation or borrower-behavior hypothesis. -/
theorem isolatedSeries {calls : List Invocation} {rs : List Outcome} {last : State}
    (pool : j.ledger.code 256 = code) (client : j.ledger.code 20 = Client.code)
    (ran : series calls j = some (rs,last)) : WatchedSeries Isolated calls j rs last := by
  apply watchSeries (images := j.ledger.code) _ rfl ran
  intro s g a same actual
  exact isolated (by rw [same,pool]) (by rw [same,client]) actual

theorem protectedHistory {k : Token.Scope} {s : System} {calls : List Invocation}
    (linked : Linked k j s) (ok : ∀ i ∈ calls, Supported i.frame) :
    ∃ rs last t, series calls j = some (rs,last) ∧
      WatchedSeries Isolated calls j rs last ∧
      Explains (Linked k) (Step k) calls j s rs last t ∧ Linked k last t := by
  obtain ⟨rs,last,t,ran,trace,post⟩ := history linked ok
  exact ⟨rs,last,t,ran,isolatedSeries linked.lender linked.borrower ran,trace,post⟩

end FormalEVM.Flash
