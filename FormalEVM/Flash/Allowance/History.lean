import FormalEVM.Flash.Allowance.Funding
import FormalEVM.Flash.Allowance.Cost
import FormalEVM.Flash.GrantIsolation

namespace FormalEVM.Flash.Allowance
open World World.Execution
open DSL.Examples.Token (supply unlimited)
open Demo (Funder keys Snapshot)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

variable [ClientSite] [Funder]

/-- A single run starts in the constructor's output world, includes both
    funding transactions and continues with any supported invocation list. -/
structure Receipt (n x y : Nat) (calls : List Invocation) (r : Grant.Installed) (p c : Outcome)
    (rs : List Outcome) (last : State) (z : System) : Prop where
  activation : Setup n x y r p c
  opening : Snapshot c.pending x y n 0
  run : series ([poolTx x,clientTx y] ++ calls) r.world = some ([p,c] ++ rs,last)
  body : series calls c.pending = some (rs,last)
  count : rs.length = calls.length
  guarded : WatchedSeries (GuardedAt borrowerSite) ([poolTx x,clientTx y] ++ calls)
    r.world ([p,c] ++ rs) last
  trace : Explains (Linked keys) (Step keys) calls c.pending (prepared n x y) rs last z
  linked : Linked keys last z
  net : OnChain c.pending last (sumBilled (fun v => v) calls rs) (sumBilled Loan.fee calls rs)

variable {n x y : Nat} {calls : List Invocation} {r : Grant.Installed} {p c : Outcome}
  {rs : List Outcome} {last : State} {z : System}

theorem Setup.snapshot (h : Setup n x y r p c) (fits : x + y ≤ supply) :
    Snapshot c.pending x y n 0 := by
  obtain ⟨a,b,d,e⟩ := balances n x y fits
  have l := h.linked
  exact ⟨Eq.trans (l.asset.rep _ l.asset.tracked) a, Eq.trans (l.asset.rep _ l.keys.move.source) b,
    Eq.trans (l.asset.rep _ l.keys.allowance) d,l.rep.trans e,l.idle⟩

theorem history (word : n < EVM.modulus) (fits : x + y ≤ supply)
    (ok : ∀ i ∈ calls, Supported i.frame) :
    ∃ r p c rs last z, Receipt n x y calls r p c rs last z := by
  obtain ⟨r,p,c,setup⟩ := setup n x y word fits
  obtain ⟨rs,last,z,ran,trace,post,count,totals⟩ := exactHistory setup.linked ok
  have chain := Demo.concat setup.run ran
  exact ⟨r,p,c,rs,last,z,setup,setup.snapshot fits,chain,ran,count,
    guardedSeries setup.deployed.pool setup.deployed.borrower chain,trace,post,
    totals.physical setup.linked post⟩

/-- Read the final balances from storage. The finite allowance covers all
    successful principals plus fees. The unlimited sentinel is preserved. -/
theorem Receipt.summary (h : Receipt n x y calls r p c rs last z) :
    let principal := sumBilled (fun v => v) calls rs
    let fees := sumBilled Loan.fee calls rs
    fees ≤ y ∧ (n ≠ unlimited → principal + fees ≤ n) ∧
    Snapshot last (x + fees) (y - fees) (if n = unlimited then n else n - (principal + fees)) fees := by
  have spent := h.net.borrower.trans h.opening.client
  have finite (small : n ≠ unlimited) :=
    (h.net.finite (by rw [h.opening.allowance];exact small)).trans h.opening.allowance
  refine ⟨by omega,fun small => by have := finite small;omega,
    by rw [h.net.lender,h.opening.lender],by omega,?_,by rw [h.net.tally,h.opening.fees,Nat.zero_add],
    h.net.idle⟩
  split
  · next full =>
      exact (h.net.infinite (h.opening.allowance.trans full)).trans full.symm
  · next small =>
      have := finite small
      omega

end FormalEVM.Flash.Allowance
