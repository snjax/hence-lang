import FormalEVM.Flash.Delta

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
open DSL.Examples.Token
open Loan (fee callback)
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 520000

/-- A complete fee cycle. The lender gains the fee, the borrower loses
    exactly that amount and covers principal plus fee with its allowance.
    Every other logical token cell is unchanged. -/
structure Net (s u : DSL.State) (n : Nat) : Prop where
  lender : u (bal 256) = s (bal 256) + fee n
  borrower : u (bal borrowerId) + fee n = s (bal borrowerId)
  covered : s permit ≠ unlimited → n + fee n ≤ s permit
  allowance : u permit = if s permit = unlimited then unlimited else s permit - (n + fee n)
  untouched : ∀ key, key ≠ bal 256 → key ≠ bal borrowerId → key ≠ permit → u key = s key

variable {s t v u : DSL.State} {n : Nat}

theorem net (limits : Limits s) (sent : Shift s t 256 borrowerId n 0) (principal : Shift t v borrowerId 256 n n)
    (premium : Shift v u borrowerId 256 (fee n) (fee n)) : Net s u n := by
  have same : t permit = s permit := by
    rw [sent.limit]; split <;> simp_all only [Nat.sub_zero]
  have finite (h : s permit ≠ unlimited) :
      v permit = s permit - n ∧ v permit ≠ unlimited := by
    have max : s permit ≤ unlimited := Nat.le_of_lt_succ (limits borrowerId 256).1
    rw [principal.limit,same,ite_eq_right h]
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [premium.credit,principal.credit,sent.debit]
  · have a := sent.credit
    have b := principal.debit
    have c := premium.debit
    omega
  · intro h
    have a := (finite h).1
    have b := principal.covered
    have c := premium.covered
    omega
  · by_cases h : s permit = unlimited
    · rw [premium.limit,principal.limit,same,h]
      simp
    · obtain ⟨a,b⟩ := finite h
      rw [ite_eq_right h,premium.limit,ite_eq_right b,a,Nat.sub_sub]
  · intro key a b d
    rw [premium.others key b a d,principal.others key b a d,sent.others key a b d]

def transfers (n : Nat) := [transfer 256 borrowerId n,transfer borrowerId 256 n,transfer borrowerId 256 (fee n)]

variable {k : Token.Scope} {p : Process} {f : Frame} {j : State} {r : Outcome}

theorem Returned.delta (h : Returned k s j f n p r) (word : n < EVM.modulus) :
    ∃ w, Loan.Asset k w r.pending ∧ Net s w n ∧
      r.pending.ledger.state.logs = j.ledger.state.logs ++ transfers n := by
  obtain ⟨t,w,req,trace⟩ := h
  have pre : Limits s := by
    obtain ⟨_,_,_,read,_,_⟩ := req
    exact read.asset.valid.valid.2
  obtain ⟨lend,logged⟩ := req.delta word
  obtain ⟨x,y,d,m,peek,_,one,two,last⟩ := trace.children
  obtain ⟨principal,paid⟩ := one.delta (peek.ready.advance _ _)
  obtain ⟨premium,charged⟩ := two.delta (one.ready.advance _ _)
  refine ⟨w,trace.asset,net pre lend principal premium,?_⟩
  have first : x.journal.ledger.state.logs = p.journal.ledger.state.logs := by
    rw [peek.journal]
    change (callback s borrowerSite n p).entry.ledger.state.logs = _
    unfold callback
    rw [Outbound.entry]
    rfl
  rw [last]
  change d.journal.ledger.state.logs = _
  change y.journal.ledger.state.logs = x.journal.ledger.state.logs ++ [transfer borrowerId 256 n] at paid
  change d.journal.ledger.state.logs = y.journal.ledger.state.logs ++ [transfer borrowerId 256 (fee n)] at charged
  rw [charged,paid,first,logged,List.append_assoc,List.append_assoc]
  rfl

end FormalEVM.Flash.Client
