import FormalEVM.DSL.Checked
import Lean.Elab.Tactic.ElabTerm

namespace FormalEVM.DSL.Fixed
open Lean

/-- Checked arithmetic in a single binding. For example,
`let dy ← checked (dx * s.y / nextX)` checks the product before division.
The ordinary term parser determines precedence and associativity. -/
scoped syntax (priority := high) "let " ident " ← " &"checked" "(" term ")" : doElem

-- Nested actions let the enclosing do elaborator create hygienic temporaries
-- in left-to-right order. Each checked operation is a separate bind in the
-- surrounding Flow, so the update compiler can inspect its operands directly.
private partial def checkedArithmetic (e : Term) (inner : Bool) : MacroM Term := do
  let binary (op x y : Term) : MacroM Term := do
    let x ← checkedArithmetic x true
    let y ← checkedArithmetic y true
    let action ← `($op $x $y)
    if inner then `((← $action:term)) else pure action
  match e with
  | `(($x)) => checkedArithmetic x inner
  | `($x + $y) => binary (← `(DSL.Checked.add)) x y
  | `($x - $y) => binary (← `(DSL.Checked.sub)) x y
  | `($x * $y) => binary (← `(DSL.Checked.mul)) x y
  | `($x / $y) => binary (← `(DSL.Checked.div)) x y
  | `($_:ident) | `($_:num) =>
    if inner then pure e else Macro.throwErrorAt e "expected a checked arithmetic operation"
  | _ => Macro.throwErrorAt e "checked accepts names, numerals, parentheses and +, -, *, /"

macro_rules
  | `(doElem| let $id:ident ← checked ($e:term)) => do
    let action ← checkedArithmetic e false
    `(doElem| let $id:ident ← $action:term)

end FormalEVM.DSL.Fixed
