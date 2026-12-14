import FormalEVM.Flash.Accounting

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
open DSL.Examples.Token (bal)
open Loan (fee owed event callback)
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 650000

def logs (n : Nat) := transfers n ++ [event 256 borrowerId n]

/-- End-to-end postcondition for this concrete lender, borrower and token.
    The representation is scoped. The logical state keeps every untouched
    cell and agrees with all physical observations on the scope. -/
structure Complete (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame) (n : Nat)
    (w : DSL.State) (out : Outcome) : Prop where
  model : ∃ u q, Loan.Receipt k s j f borrowerSite n u q out ∧
    ∀ cell : Token.Cell, k cell → u cell.key = w cell.key
  borrower : ∃ p r, Loan.Funded k s j f borrowerSite n p ∧
    run (callback s borrowerSite n p).entry (callback s borrowerSite n p).child = some r ∧ Returned k s j f n p r
  asset : Loan.Asset k w out.pending
  balances : Net s w n
  reply : out.exit = .returned (EVM.write 32 (fee n))
  tally : funds out.pending = funds j + fee n
  fits : funds j + fee n < EVM.modulus
  idle : phaseWord out.pending f = 0
  events : out.pending.ledger.state.logs = j.ledger.state.logs ++ logs n

variable {k : Token.Scope} {s u : DSL.State} {n : Nat} {q : Process}
  {j : State} {f : Frame} {out : Outcome}

private theorem accepted (profile : Profile k j f) {p : Process} {r : Outcome}
    (sent : Loan.Funded k s j f borrowerSite n p)
    (done : Loan.Returned k s j f borrowerSite n p r u) :
    Returned k s j f n p r := by
  obtain ⟨a,ran,spec⟩ := executes profile sent
  have eq := Option.some.inj (ran.symm.trans done.call)
  rw [eq] at spec
  exact spec done.accepted.1

private theorem kept {p : Process} {r : Outcome} (done : Loan.Returned k s j f borrowerSite n p r u) :
    (Loan.recheck s borrowerSite n p r).journal.ledger.state.current = r.pending.ledger.state.current ∧
    (Loan.recheck s borrowerSite n p r).journal.ledger.state.logs = r.pending.ledger.state.logs := by
  let c := Loan.hook borrowerSite n (owed s n)
  let q := c.after (Loan.opened borrowerSite p) r
  change q.journal.ledger.state.current = _ ∧ q.journal.ledger.state.logs = _
  unfold q
  rw [c.journal _ r done.accepted]
  exact ⟨rfl,rfl⟩

theorem complete (profile : Profile k j f) (receipt : Loan.Receipt k s j f borrowerSite n u q out) :
    ∃ w, Complete k s j f n w out := by
  obtain ⟨p,r,y,sent,done,read,post⟩ := receipt.callsVerified.loan
  have trace := accepted profile sent done
  have word : n < EVM.modulus := Nat.lt_of_le_of_lt
    (Nat.le_trans sent.enough (by
      obtain ⟨_,_,_,_,x,_,_⟩ := sent.prefixCalls
      exact x.asset.bound : s (bal 256) ≤ DSL.Examples.Token.supply)) (by decide)
  obtain ⟨w,asset,net,events⟩ := trace.delta word
  obtain ⟨current,logsBefore⟩ := kept done
  have agree (cell : Token.Cell) (track : k cell) : u cell.key = w cell.key := by
    have a := done.asset.rep cell track
    have b := asset.rep cell track
    change (Loan.recheck s borrowerSite n p r).journal.ledger.state.current 30 cell.slot = u cell.key at a
    rw [current] at a
    exact a.symm.trans b
  have paid : owed s n ≤ u (bal 256) :=
    Nat.le_of_eq (net.lender.symm.trans (agree (.balance 256) profile.keys.move.dest).symm)
  obtain ⟨valid,slot,idle,settled,fit⟩ := receipt.success (receipt.funded.mpr paid)
  rw [profile.lender] at slot fit settled
  refine ⟨w,⟨u,q,receipt,agree⟩,⟨p,r,sent,done.call,trace⟩,
    ⟨valid.installed,asset.valid,?_,asset.tracked⟩,net,?_,slot,fit,idle,?_⟩
  · intro cell mem
    exact (valid.rep cell mem).trans (agree cell mem)
  · rw [receipt.exactResult,Loan.outcome,ite_eq_left paid]
  · rw [settled,post,read.logs,logsBefore,events,List.append_assoc]
    rfl

/-- Any initial gas budget and any warm/cold state or depth. At the
    top-level boundary every failure restores exactly the entry state.
    Success carries actual child execution, the DSL result, conservation,
    phase restoration, gas, and all four emitted events. -/
theorem certified (profile : Profile k j f)
    (installed : j.ledger.code f.codeAt = Flash.code)
    (ok : Allowed (phaseWord j f) f .loan) (asset : Loan.Asset k s j)
    (addr : arg (Pure.input f) 4 = borrowerId) (amount : arg (Pure.input f) 36 = n) :
    ∃ out, run j f = some out ∧
      ((out.pending = j ∧ out.exit.success = false) ∨ ∃ w, Complete k s j f n w out) := by
  rcases verified profile installed ok asset addr amount with stop|⟨u,q,out,ran,receipt⟩
  · obtain ⟨out,ran,rollback,fail⟩ := abortRun (by rw [profile.target]; rfl) stop
    exact ⟨out,ran,.inl ⟨rollback,fail⟩⟩
  exact ⟨out,ran,.inr (complete profile receipt)⟩

end FormalEVM.Flash.Client
