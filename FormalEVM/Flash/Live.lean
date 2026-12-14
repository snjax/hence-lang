import FormalEVM.Flash.Solvency
import FormalEVM.Flash.ResolveLive
import FormalEVM.Flash.InvokeLive

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
open Loan
open DSL.Examples.Token (bal)
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 720000

/-- Sufficient execution budget, excluding transaction intrinsic gas. -/
def loanReserve : Nat := 165000

variable {k : Token.Scope} {s : DSL.State} {j : State} {f : Frame} {n : Nat}

/-- A valid, solvent loan to the concrete client succeeds. Includes its
    blocked view attempt, two nested repayments and the final balance read.
    The bound works with arbitrary access lists and storage warmth. -/
theorem progress (profile : Profile k j f)
    (installed : j.ledger.code f.codeAt = Flash.code)
    (ok : Allowed (phaseWord j f) f .loan) (asset : Loan.Asset k s j)
    (addr : arg (Pure.input f) 4 = borrowerId) (amount : arg (Pure.input f) 36 = n)
    (valid : Solvent s n) (fit : funds j + fee n < EVM.modulus)
    (room : j.depth + 3 ≤ 1024) (funded : loanReserve ≤ f.gas) :
    ∃ out w, run j f = some out ∧ Complete k s j f n w out ∧
      f.gas ≤ out.gasLeft + loanReserve := by
  unfold loanReserve at funded ⊢
  have word : n < EVM.modulus := amount ▸ EVM.read_lt 32 _
  obtain ⟨t,v,u,push,principal,premium,exactPaid⟩ := valid.payments asset.valid word
  obtain ⟨p,sent,req,depth,left⟩ := fundLive profile installed ok asset addr amount
    valid.positive valid.cash push (by omega) (by omega)
  obtain ⟨r,done,used,depth'⟩ := invokeLive profile sent req word principal premium
    (by omega) (by omega)
  obtain ⟨q,info,spent⟩ := reconcileLive sent done (by omega) (by omega)
  have paid : owed s n ≤ u (bal 256) := Nat.le_of_eq exactPaid.symm
  have tallyBound : tally q + fee n < EVM.modulus := by
    rw [tally,info.owner,info.fees,profile.lender]
    exact fit
  have bound : u (bal 256) < EVM.modulus := Nat.lt_of_le_of_lt info.asset.bound (by decide)
  have result := resolveLive (p := q) (n := n) (b := u (bal 256)) (due := owed s n)
    info.installed info.cpu info.writable info.borrower sent.representable bound word paid
    tallyBound (by omega)
  have native : precompile f.codeAt = false := by rw [profile.target]; rfl
  have ran := run_of_path native info.path (result j)
  have receipt := confirmed info sent (congrArg Fin.val profile.lender) (fun _ => tallyBound)
  obtain ⟨w,ok'⟩ := complete profile receipt
  refine ⟨_,w,ran,ok',?_⟩
  have cost := (settleBound (project q.journal q.env.owner) (context q.journal q.env) n).1
  rw [Loan.outcome,ite_eq_left paid]
  change f.gas ≤ q.env.gas - 27 -
    ((meter (project q.journal q.env.owner) (context q.journal q.env) n).cost + 106) + 165000
  omega

/-- With the stated headroom the economic precondition and the
    representability of fees exactly characterize runtime success. -/
theorem success_iff (profile : Profile k j f)
    (installed : j.ledger.code f.codeAt = Flash.code)
    (ok : Allowed (phaseWord j f) f .loan) (asset : Loan.Asset k s j)
    (addr : arg (Pure.input f) 4 = borrowerId) (amount : arg (Pure.input f) 36 = n)
    (room : j.depth + 3 ≤ 1024) (funded : loanReserve ≤ f.gas) :
    (∃ out, run j f = some out ∧ out.exit.success = true) ↔
      Solvent s n ∧ funds j + fee n < EVM.modulus := by
  constructor
  · rintro ⟨out,ran,success⟩
    obtain ⟨r,actual,status⟩ := certified profile installed ok asset addr amount
    have same := Option.some.inj (actual.symm.trans ran)
    subst r
    rcases status with fail|⟨w,receipt⟩
    · exact False.elim (Bool.false_ne_true (fail.2.symm.trans success))
    exact ⟨receipt.solvent,receipt.fits⟩
  · rintro ⟨valid,fit⟩
    obtain ⟨out,_,ran,result,_⟩ := progress profile installed ok asset addr amount valid fit room funded
    exact ⟨out,ran,by rw [result.reply]; rfl⟩

end FormalEVM.Flash.Client
