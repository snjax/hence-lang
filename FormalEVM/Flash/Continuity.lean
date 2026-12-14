import FormalEVM.Flash.Entry

namespace FormalEVM.Flash.Client
open World World.Execution
open DSL.Examples.Token (bal)
open Loan (callback owed)
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 520000

variable {k : Token.Scope} {s t w : DSL.State} {j : State} {f : Frame}
  {p q : Process} {z n b : Nat} {c : Route} {r out : Outcome}

private theorem Paid.kept (h : Paid k s t z c p q) :
    q.journal.ledger.code = p.journal.ledger.code := by
  obtain ⟨r,_,_,_,rep,eq,_⟩ := h.paid
  rw [eq]
  change r.pending.ledger.code = _
  rw [rep.installed,c.entry]
  rfl

theorem Trace.kept (h : Trace k s t z j f n b r) : r.pending.ledger.code = j.ledger.code := by
  obtain ⟨p,q,v,_,probe,_,first,second,eq⟩ := h.children
  have done : r.pending.ledger.code = v.journal.ledger.code :=
    congrArg (fun x : Outcome => x.pending.ledger.code) eq
  have a : v.journal.ledger.code = q.journal.ledger.code := second.kept
  have b : q.journal.ledger.code = p.journal.ledger.code := first.kept
  have c : p.journal.ledger.code = j.ledger.code := by rw [probe.journal]; rfl
  exact done.trans (a.trans (b.trans c))

private theorem Returned.kept (h : Returned k s j f n p r) :
    r.pending.ledger.code = j.ledger.code := by
  obtain ⟨_,_,req,hook⟩ := h
  have kept : p.journal.ledger.code = j.ledger.code := by
    obtain ⟨x,y,_,read,sent,rfl⟩ := req
    exact sent.checked.installed.trans read.checked.installed
  have start : (callback s borrowerSite n p).entry.ledger.code = p.journal.ledger.code := by
    rw [callback,Outbound.entry]; rfl
  exact hook.kept.trans (start.trans kept)

theorem Complete.kept (profile : Profile k j f) (h : Complete k s j f n w out) :
    out.pending.ledger.code = j.ledger.code := by
  obtain ⟨u,q,receipt,same⟩ := h.model
  have paid : u (bal 256) = owed s n :=
    (same (.balance 256) h.asset.tracked).trans h.balances.lender
  obtain ⟨p,r,y,sent,done,read,rfl⟩ := receipt.callsVerified.loan
  obtain ⟨r',actual,spec⟩ := executes profile sent
  have eq := Option.some.inj (actual.symm.trans done.call)
  rw [eq] at spec
  have installed := (spec done.accepted.1).kept
  rw [receipt.exactResult,Loan.outcome,ite_eq_left (Nat.le_of_eq paid.symm)]
  refine read.checked.installed.trans ?_
  let hook := Loan.hook borrowerSite n (owed s n)
  change (hook.after (Loan.opened borrowerSite p) r).journal.ledger.code = _
  rw [hook.journal _ _ done.accepted]
  exact installed

end FormalEVM.Flash.Client
