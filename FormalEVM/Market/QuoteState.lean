import FormalEVM.Market.QuoteSpec

namespace FormalEVM.Market.Quote
open World World.Execution
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 32000
set_option maxHeartbeats 500000

variable {j : State} {f : Frame} {s : DSL.State} {token : Address} {d : Direction} {e : Exact}
  {p q : Process} {n : Nat} {agrees : Exit → Prop} {ex : Exit} {a : Outcome}

private theorem finalLedger {cost : Nat} (before : q.journal.ledger = j.ledger)
    (eq : some a = Gate.finalResult j q cost q.journal ex) : a.pending.ledger = j.ledger := by
  unfold Gate.finalResult at eq
  split at eq
  · cases eq; rfl
  · cases eq
    simp only
    split <;> first | assumption | rfl

private theorem answeredLedger (before : p.journal = j)
    (h : Answered j p q d e n agrees ex (some a)) : a.pending.ledger = j.ledger := by
  apply finalLedger _ h.2.2
  rw [h.2.1,before]

attribute [local irreducible] Query.ready Query.entry Query.child Query.fee Query.finish
  EVM.read landing entry Exchange.amount fee

private theorem resolvedLedger (before : p.journal = j)
    (h : Resolution j p token d e n agrees (some a)) : a.pending.ledger = j.ledger := by
  unfold Resolution at h
  dsimp only at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  obtain ⟨_,h⟩ := h
  split at h
  · exact answeredLedger before h
  split at h
  · contradiction
  · exact answeredLedger before h.1

private theorem same (j : State) (f : Frame) (gas : Nat) (cpu : EVM.Frame) :
    (next (start j f) gas cpu j).journal = j := rfl

theorem Agreement.preserved (h : Agreement j f s token d e) (ran : run j f = some a) :
    a.pending.ledger = j.ledger := by
  unfold Agreement at h
  dsimp only at h
  rw [ran] at h
  split at h
  · have stop := h.2
    unfold Gate.rejected at stop
    split at stop <;> cases stop <;> rfl
  split at h
  · cases h; rfl
  apply resolvedLedger _ h
  unfold entry
  exact same j f _ _

end FormalEVM.Market.Quote
