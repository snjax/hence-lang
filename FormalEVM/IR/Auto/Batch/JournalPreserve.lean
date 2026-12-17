import FormalEVM.IR.Auto.Batch.JournalExtension
import FormalEVM.World.LeafPreserve

namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay

variable {α : Type} {l : LeafSpec α} {accepts : ExceptionSet} {ext : Extension α}
  {s t : α} {qs : List RecordedCall}

/-- Carry a predicate across ordinary calls, observed descendants and the
    certified extension. A failed or discarded root keeps the entry value. -/
theorem Extended.preserve (history : Extended l accepts ext s qs t)
    (P : α → Prop) (initial : P s)
    (direct : ∀ q ∈ qs, q.frame.owner = l.target →
      ∀ a b, l.post q.entry q.frame q.receipt a b → P a → P b)
    (nested : ∀ q ∈ qs, q.frame.owner ≠ l.target →
      ∀ x ∈ q.receipt.observed, x.frame.owner = l.target →
      ∀ k o a b, l.post k x.frame o a b → P a → P b)
    (writer : ∀ q ∈ qs, ∀ a b, ext a q b → P a → P b) : P t := by
  induction history with
  | nil => exact initial
  | @ordinary q _ _ _ _ _ one _ _ ih =>
    refine ih ?_ (fun r m => direct r (.tail _ m))
      (fun r m => nested r (.tail _ m)) (fun r m => writer r (.tail _ m))
    cases one with
    | cons _ here away _ tail =>
      cases tail
      split
      · by_cases own : q.frame.owner = l.target
        · exact direct q (.head _) own _ _ (here own).2.1 initial
        · exact (away own).preserve P initial initial (nested q (.head _) own)
      · exact initial
  | extension _ _ _ _ post _ _ ih =>
    refine ih ?_ (fun r m => direct r (.tail _ m))
      (fun r m => nested r (.tail _ m)) (fun r m => writer r (.tail _ m))
    split
    · exact writer _ (.head _) _ _ post initial
    · exact initial

/-- Expose the model passed to the tail, tied to the journal selected by
    both the receipt and the enclosing caller's decision to keep it. -/
theorem Extended.tailReady {q : RecordedCall} (history : Extended l accepts ext s (q :: qs) t) :
    ∃ u, l.ready q.entry s ∧
      l.ready (if q.keep && q.receipt.exit.success then q.receipt.pending else q.entry) u ∧
      Extended l accepts ext u qs t := by
  cases history with
  | ordinary _ one _ rest =>
    cases one with
    | cons entry _ _ pending tail =>
      cases tail
      exact ⟨_,entry,by split <;> assumption,rest⟩
  | extension _ _ _ entry _ pending rest =>
    exact ⟨_,entry,by split <;> assumption,rest⟩

end FormalEVM.IR.Auto.Batch.JournalReplay
