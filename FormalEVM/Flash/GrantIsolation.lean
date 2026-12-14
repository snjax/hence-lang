import FormalEVM.Flash.GrantDemo
import FormalEVM.Flash.Isolation

namespace FormalEVM.Flash.Demo
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable {r : Grant.Installed} {p c a b d e : Outcome} {z t : System}

theorem Scenario.watched (h : Scenario r p c a b d e z t) :
    WatchedSeries Isolated script r.world [p,c,a,b,d,e] e.pending :=
  isolatedSeries h.activation.deployed.pool h.activation.deployed.borrower h.run

private theorem concat {left right : List Invocation} {start middle last : State}
    {before after : List Outcome} (head : series left start = some (before,middle))
    (tail : series right middle = some (after,last)) :
    series (left ++ right) start = some (before ++ after,last) := by
  induction left generalizing start before with
  | nil =>
    rw [series] at head
    cases head
    exact tail
  | cons i rest ih =>
    rw [series] at head
    cases ran : run (i.enter start) i.frame with
    | none => rw [ran] at head; contradiction
    | some out =>
      simp only [ran,bind,Option.bind] at head
      cases more : series rest out.pending with
      | none => rw [more] at head; contradiction
      | some pair =>
        obtain ⟨rs,endState⟩ := pair
        rw [more] at head
        cases head
        rw [List.cons_append, List.cons_append, series, ran]
        simp [ih more]

/-- A single chain of receipts, including the two funding transfers, both
    accepted and both rejected loans, and every supported continuation.
    The deployment certificate also fixes the constructor's sole observation
    as the token approval from the address still under construction. -/
theorem protectedScenario {calls : List Invocation} (ok : ∀ i ∈ calls, Supported i.frame) :
    ∃ r p c a b d e z t rs final, Scenario r p c a b d e z t ∧
      series (script ++ calls) r.world = some ([p,c,a,b,d,e] ++ rs,final) ∧
      WatchedSeries Isolated (script ++ calls) r.world ([p,c,a,b,d,e] ++ rs) final ∧
      OnChain e.pending final 0 0 ∧ sumBilled Loan.fee calls rs = 0 := by
  obtain ⟨r,p,c,a,b,d,e,z,t,h⟩ := scenario
  obtain ⟨rs,final,ran,_,totals,billed⟩ := future h ok
  have chain := concat h.run ran
  exact ⟨r,p,c,a,b,d,e,z,t,rs,final,h,chain,
    isolatedSeries h.activation.deployed.pool h.activation.deployed.borrower chain,totals,billed⟩

/-- Inspect a receipt, including a failed loan. The proof is indexed by
    the entry journal of each individual nested call. No view call or
    second loan can observe the lender under the active lock. -/
theorem Scenario.guarded (h : Scenario r p c a b d e z t) {out : Outcome}
    (mem : out ∈ [p,c,a,b,d,e]) :
    ∃ visits : List Visit, out.observed = visits.map Visit.observation ∧
      ∀ v ∈ visits, Visit.Checked Isolated v ∧
        (v.ticket.child.codeAt = 256 → phaseWord v.ticket.entry v.ticket.child ≠ 0 →
          Silent v.ticket.entry v.ticket.child v.result ∨
            Repayment v.ticket.entry v.ticket.child) := by
  obtain ⟨_,_,_,_,visits,obs,checked⟩ := h.watched.receipt mem
  refine ⟨visits,obs,?_⟩
  intro v hv
  have cert := checked v hv
  refine ⟨cert,fun target locked => ?_⟩
  by_cases paid : Repayment v.ticket.entry v.ticket.child
  · exact .inr paid
  exact .inl (cert.verified.locked target locked paid)

end FormalEVM.Flash.Demo
