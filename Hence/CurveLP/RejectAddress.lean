import Hence.CurveLP.Dispatch
import Hence.CurveLP.IssueBlocks
import Hence.IR.Auto.RejectAddress

namespace Hence.CurveLP
open EVM IR
set_option maxRecDepth 16000

/-- Even after passing the selector, length and value checks a dirty
    first address aborts before any issuer or balance lookup. -/
theorem rejectAddress {m : Method} {i : Input} (which : m ∈ [.set_minter, .mint, .burnFrom])
    (ok : Accepts m i) (bad : ¬ (read 32 (i.data.drop 4) < 2^160))
    (e : Storage.Env) (s : Storage.State) :
    ∃ cost, ∀ gas, Storage.run code i e gas s = Region.denied s cost gas := by
  cases m <;> simp at which
  all_goals
    have h := enter ok e s
    reject_width h using [Hence.CurveLP.IssueBlocks] invalid bad via rejectValid

end Hence.CurveLP
