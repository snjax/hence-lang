import FormalEVM.Flash.GrantPlay
import FormalEVM.Flash.GrantAddress

namespace FormalEVM.Flash.Demo
open World World.Execution
open DSL.Examples.Token (bal unlimited)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

variable [ClientSite] [g : Funder]

def script := [poolTx,clientTx,ask 31,ask 10,ask 19,ask 1]

structure Accounts (z : System) (pool cash left paid : Nat) : Prop where
  lender : z.token (bal 256) = pool
  client : z.token (bal borrowerId) = cash
  allowance : z.token Client.permit = left
  fees : View.fees z.lender = paid

structure Final (j : State) : Prop where
  lender : readToken j (.balance 256) = 102
  client : readToken j (.balance borrowerId) = 3
  allowance : readToken j (.allowance borrowerId 256) = 0
  fees : Client.funds j = 2
  idle : j.ledger.state.transient 256 0 = 0

private theorem initialBook : Accounts prepared 100 5 31 0 :=
  ⟨balances.1,balances.2.1,balances.2.2.1,balances.2.2.2⟩

omit [Funder] in
private theorem update {z t : System} {n pool cash left paid : Nat}
    (h : Accounts z pool cash left paid) (step : Totals z t n 1) (finite : left ≠ unlimited) :
    Accounts t (pool+1) (cash-1) (left-(n+1)) (paid+1) := by
  have available := (step.finite (by rw [h.allowance];exact finite)).2
  have spent := step.borrower
  rw [h.client] at spent
  rw [h.allowance] at available
  exact ⟨by rw [step.lender,h.lender],by omega,by omega,by rw [step.tally,h.fees]⟩

/-- Token slots and the lender's persistent fee and transient lock slots
    at a receipt boundary, including the two reverted calls. -/
structure Snapshot (j : State) (pool cash left paid : Nat) : Prop where
  lender : readToken j (.balance 256) = pool
  client : readToken j (.balance borrowerId) = cash
  allowance : readToken j (.allowance borrowerId 256) = left
  fees : Client.funds j = paid
  idle : j.ledger.state.transient 256 0 = 0

private theorem observe {j : State} {z : System} {pool cash left paid : Nat}
    (h : Linked keys j z) (a : Accounts z pool cash left paid) :
    Snapshot j pool cash left paid :=
  ⟨Eq.trans (h.asset.rep _ h.asset.tracked) a.lender,
    Eq.trans (h.asset.rep _ h.keys.move.source) a.client,
    Eq.trans (h.asset.rep _ h.keys.allowance) a.allowance,h.rep.trans a.fees,h.idle⟩

private theorem finalBook {j : State} {z : System} (h : Linked keys j z)
    (a : Accounts z 102 3 0 2) : Final j :=
  let snap := observe h a
  ⟨snap.lender,snap.client,snap.allowance,snap.fees,snap.idle⟩

omit [ClientSite] [Funder] in
private theorem cons {i : Invocation} {rest : List Invocation} {j l : State} {a : Outcome}
    {rs : List Outcome} (first : run (i.enter j) i.frame = some a)
    (tail : series rest a.pending = some (rs,l)) :
    series (i :: rest) j = some (a :: rs,l) := by
  rw [series,first]; simp [tail]

/-- An end-to-end witness with no assumed allowance or initial liquidity.
    The first request is one unit short for its fee. After rollback two
    successful loans exhaust the allowance, and a fourth request fails. -/
structure Scenario (r : Grant.Installed) (p c a b d e : Outcome) (z t : System) : Prop where
  activation : Setup r p c
  first : Refused c.pending 31 a
  second : Played a.pending prepared 10 b z
  third : Played b.pending z 19 d t
  fourth : Refused d.pending 1 e
  run : series script r.world = some ([p,c,a,b,d,e],e.pending)
  totals : OnChain c.pending e.pending 29 2
  finalState : Final e.pending
  linked : Linked keys e.pending t

theorem scenarioFrom {r : Grant.Installed} (cert : Grant.Certificate lender asset payer r) :
    ∃ p c a b d e z t, Scenario r p c a b d e z t := by
  obtain ⟨p,c,init⟩ := setupFrom cert
  obtain ⟨a,first,pre⟩ := refuse (n := 31) init.linked (wire (by decide))
    (by rw [initialBook.allowance];decide)
  obtain ⟨b,z,second⟩ := play (n := 10) pre (wire (by decide))
    ⟨by decide,by rw [initialBook.lender];decide,by rw [initialBook.client];decide,
      by rw [initialBook.allowance];decide⟩ (by rw [initialBook.fees];decide)
  have one : Accounts z 101 4 20 1 := update initialBook second.delta (by decide)
  obtain ⟨d,t,third⟩ := play (n := 19) second.post (wire (by decide))
    ⟨by decide,by rw [one.lender];decide,by rw [one.client];decide,
      by rw [one.allowance];decide⟩ (by rw [one.fees];decide)
  have two : Accounts t 102 3 0 2 := update one third.delta (by decide)
  obtain ⟨e,fourth,post⟩ := refuse (n := 1) third.post (wire (by decide))
    (by rw [two.allowance];decide)
  refine ⟨p,c,a,b,d,e,z,t,init,first,second,third,fourth,?_,
    (second.delta.trans third.delta).physical init.linked post,finalBook post two,post⟩
  exact cons init.pool.run (cons init.borrower.run (cons first.run
    (cons second.run (cons third.run (cons fourth.run rfl)))))

theorem scenario : ∃ r p c a b d e z t, Scenario r p c a b d e z t := by
  obtain ⟨r,cert⟩ := Grant.bootstrap funded payer g.cold
  exact ⟨r,scenarioFrom cert⟩

theorem Scenario.snapshots {r p c a b d e z t} (h : Scenario r p c a b d e z t) :
    Snapshot c.pending 100 5 31 0 ∧ Snapshot a.pending 100 5 31 0 ∧
    Snapshot b.pending 101 4 20 1 ∧ Snapshot d.pending 102 3 0 2 ∧ Snapshot e.pending 102 3 0 2 := by
  have opening : Linked keys a.pending prepared := by
    rw [h.first.rollback]
    exact h.activation.linked.opening {warm := fun a => a == payer || a == (256 : Address)}
  have one : Accounts z 101 4 20 1 := update initialBook h.second.delta (by decide)
  have two : Accounts t 102 3 0 2 := update one h.third.delta (by decide)
  exact ⟨observe h.activation.linked initialBook,observe opening initialBook,
    observe h.second.post one,observe h.third.post two,observe h.linked two⟩

/-- Any later sequence targeting this same pair starts from the final
    physical state. A zero remaining allowance prevents future billing. -/
theorem future {r p c a b d e z t} (h : Scenario r p c a b d e z t)
    {calls : List Invocation} (ok : ∀ i ∈ calls, Supported i.frame) :
    ∃ receipts final, series calls e.pending = some (receipts,final) ∧
      receipts.length = calls.length ∧ OnChain e.pending final 0 0 ∧
      sumBilled Loan.fee calls receipts = 0 := by
  obtain ⟨rs,w,ran,length,chain⟩ := physicalHistory h.linked ok
  have finite := chain.finite (by rw [h.finalState.allowance];decide)
  rw [h.finalState.allowance] at finite
  have no : sumBilled (fun n => n) calls rs = 0 := by omega
  have fees : sumBilled Loan.fee calls rs = 0 := by omega
  rw [no,fees] at chain
  exact ⟨rs,w,ran,length,chain,fees⟩

end FormalEVM.Flash.Demo
