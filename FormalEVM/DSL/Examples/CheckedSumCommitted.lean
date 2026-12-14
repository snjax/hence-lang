import FormalEVM.DSL.Examples.CheckedSum
import FormalEVM.DSL.Cell.Committed

namespace FormalEVM.DSL.Examples.CheckedSum

/-- Storage evolves only through the subsequence of successful updates.
    This connects external traces to the original, more permissive invariant
    which also allows intervening failed submissions. -/
theorem committed {sender : Nat} {created : Outcome} {s t : State} {ys : List Nat}
    (init : CheckedSum.initializes sender [] created s)
    (h : Cell.Committed CheckedSum "update" s ys t) : History ys t := by
  induction h with
  | nil => exact .create init
  | write _ input step ok ih =>
    have extended := History.submit ih input step
    rw [ok] at extended
    exact extended

end FormalEVM.DSL.Examples.CheckedSum
