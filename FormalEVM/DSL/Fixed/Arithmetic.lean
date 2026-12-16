import FormalEVM.DSL.Fixed.Contract

/-! Opt in to computed Fixed views. Use the same checked word arithmetic and
    the same intermediate failure semantics as a checked binding in an action. -/
namespace FormalEVM.DSL.Fixed
open Lean

scoped syntax (priority := high) &"checked" "(" term ")" : term

macro_rules
  | `(checked ($e:term)) => `(do
      let value ← checked ($e)
      return value)

end FormalEVM.DSL.Fixed
