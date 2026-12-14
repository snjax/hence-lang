import FormalEVM.DSL.Cell

namespace FormalEVM.DSL.Cell

/-- Projection of a cell's call history to successful public updates. Each
    recorded input is a uint256. Each witness includes the actual transition,
    caller, static flag and returned value. -/
inductive Committed (c : Contract) (u : String) (start : State) :
    List Nat → State → Prop
  | nil : Committed c u start [] start
  | write {s t : State} {ys : List Nat} {sender y n : Nat} {static : Bool} {out : Outcome} :
      Committed c u start ys s → y < 2^256 →
      c.admits u {args := [y],sender,read := s,static} [] out t →
      out.result = .success n →
      Committed c u start (ys ++ [y]) t

theorem Committed.arguments {c : Contract} {u : String} {s t : State} {ys : List Nat}
    (h : Committed c u s ys t) : ∀ y ∈ ys, y < 2^256 := by
  induction h with
  | nil => simp
  | write _ fit _ _ ih =>
    intro y member
    rcases List.mem_append.mp member with earlier|here
    · exact ih _ earlier
    · obtain rfl := List.mem_singleton.mp here
      exact fit

end FormalEVM.DSL.Cell
