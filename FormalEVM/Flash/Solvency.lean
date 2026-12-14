import FormalEVM.Flash.Certified
import FormalEVM.Flash.Solvent

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
open DSL.Examples.Token (bal supply unlimited)
open Loan (fee)
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 350000

variable {k : Token.Scope} {s w : DSL.State} {j : State} {f : Frame} {n : Nat} {out : Outcome}

/-- Every success has sufficient cash, allowance and fee coverage,
    including when the token implements infinite approvals. -/
theorem Complete.solvent (ok : Complete k s j f n w out) : Solvent s n := by
  obtain ⟨_,_,sent,_⟩ := ok.borrower
  have cash := sent.enough
  have premium := ok.balances.borrower
  refine ⟨sent.positive,cash,by omega,?_⟩
  by_cases full : s permit = unlimited
  · rw [full]
    have limit := ok.asset.bound
    rw [ok.balances.lender] at limit
    exact Nat.le_trans (Nat.add_le_add_right cash _) (Nat.le_trans limit (by decide : supply ≤ unlimited))
  exact ok.balances.covered full

/-- No amount of gas can compensate for an insolvent request. On
    failure both the lender and all descendants roll back to entry. -/
theorem rejected (profile : Profile k j f)
    (installed : j.ledger.code f.codeAt = Flash.code)
    (ok : Allowed (phaseWord j f) f .loan) (asset : Loan.Asset k s j)
    (addr : arg (Pure.input f) 4 = borrowerId) (amount : arg (Pure.input f) 36 = n)
    (bad : ¬ (Solvent s n ∧ funds j + fee n < EVM.modulus)) :
    ∃ out, run j f = some out ∧ out.pending = j ∧ out.exit.success = false := by
  obtain ⟨r,ran,fail|⟨w,result⟩⟩ := certified profile installed ok asset addr amount
  · exact ⟨r,ran,fail⟩
  exact False.elim (bad ⟨result.solvent,result.fits⟩)

end FormalEVM.Flash.Client
