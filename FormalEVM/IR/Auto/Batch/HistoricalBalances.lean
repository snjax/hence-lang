import FormalEVM.IR.Auto.Batch.RoleBalances

/-! Transpose one balance series per observed key into one certificate per
receipt. The code map stays fixed, but the opening balances advance to the
actual receipt even after a failure or a frame with no children. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open World.Execution FrameProof DSL.Fixed

def ForTracked (caller : World.Address) (images : Remote.Images) (vs : List Visit)
    (P : World.Address → Nat → Prop) : Prop :=
  ∀ token, images token = Token.code → ∀ who, Tracks caller token who (vs.map Visit.entryValue) →
    P token who

inductive HistoricalBalances (caller : World.Address) (images : Remote.Images) :
    State → List Outcome → List (List Visit) → Prop
  | nil {opening} : HistoricalBalances caller images opening [] []
  | step {opening o vs receipts chunks}
      (committed : o.exit.success = true → ForTracked caller images vs (fun token who =>
        FlowBalance caller token who (vs.map Visit.entryValue)
          (balance opening token who) (balance o.pending token who)))
      (reverted : o.exit.success = false → ForTracked caller images vs (fun token who =>
        balance o.pending token who = balance opening token who))
      (tail : HistoricalBalances caller images o.pending receipts chunks) :
      HistoricalBalances caller images opening (o :: receipts) (vs :: chunks)

variable {caller : World.Address} {images : Remote.Images} {opening j final : State}
    {calls : List Invocation} {o : Outcome} {vs : List Visit}
    {receipts : List Outcome} {chunks : List (List Visit)}

theorem HistoricalBalances.committed
    (h : HistoricalBalances caller images opening (o :: receipts) (vs :: chunks))
    (ok : o.exit.success = true) : ForTracked caller images vs (fun token who =>
      FlowBalance caller token who (vs.map Visit.entryValue)
        (balance opening token who) (balance o.pending token who)) := by
  cases h with | step yes _ _ => exact yes ok

theorem HistoricalBalances.reverted
    (h : HistoricalBalances caller images opening (o :: receipts) (vs :: chunks))
    (failed : o.exit.success = false) : ForTracked caller images vs (fun token who =>
      balance o.pending token who = balance opening token who) := by
  cases h with | step _ no _ => exact no failed

theorem HistoricalBalances.tail
    (h : HistoricalBalances caller images opening (o :: receipts) (vs :: chunks)) :
    HistoricalBalances caller images o.pending receipts chunks := by
  cases h with | step _ _ next => exact next

/-- Each key is selected globally before any frame is dropped. This keeps
keys first observed deep in the history, without a new alignment premise. -/
private theorem historicalOfSeries
    (history : Sessions caller calls j receipts final chunks)
    (selected : ∀ vs ∈ chunks, ForTracked caller images vs (fun token who =>
      BalanceSeries caller token who (balance opening token who) receipts chunks
        (balance final token who))) :
    HistoricalBalances caller images opening receipts chunks := by
  induction history generalizing opening with
  | nil => exact .nil
  | @cons _ _ _ o _ _ vs _ _ _ _ _ _ ih =>
    have head := selected vs (.head _)
    refine .step (fun ok token code who access => (head token code who access).committed ok)
      (fun fail token code who access => (head token code who access).reverted fail) (ih ?_)
    intro later mem token code who access
    exact (selected later (.tail _ mem) token code who access).tail

/-- Project the last field of a balanced session. No extra key membership
or per-transaction token preconditions are needed. -/
theorem Sessions.historical {extra : Keys}
    (history : Sessions caller calls j receipts final chunks)
    (facts : ∀ token, listed ((chunks.flatMap tokenCalls).map Request.target) token → ∀ who,
      scope caller (chunks.flatMap tokenCalls) (observers (chunks.flatMap tokenCalls) extra)
        token (.balance who) →
        BalanceSeries caller token who (balance opening token who) receipts chunks
          (balance final token who)) :
    HistoricalBalances caller j.ledger.code opening receipts chunks :=
  historicalOfSeries history fun _ part _ installed _ access =>
    history.select facts installed part access

end FormalEVM.IR.Auto.Batch.Timed.Calls
