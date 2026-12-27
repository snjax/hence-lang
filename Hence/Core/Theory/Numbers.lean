import Hence.Core.Tactic

/-! The arithmetic of a theorem, done by what proves the conditions of the bytecode and the invariants of a source. It knows products,
quotients by an unknown and their rounding, and asks Z3 or cvc5 where that is needed. The report names each such answer. -/
namespace Hence.Core.Theory
open Lean Meta Elab Tactic

/-- Closes a goal about natural numbers from the facts at hand. -/
elab "by_numbers" : tactic => withMainContext do
  match ← Hence.Core.Tactic.attempt (← getMainGoal) with
  | .proved => replaceMainGoal []
  | .refuted _ text => throwError "by_numbers: this is false for some numbers\n{text}"
  | .stuck text => throwError "by_numbers: not proved\n{text}"

end Hence.Core.Theory
