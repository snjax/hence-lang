import FormalEVM.World.ReadPath.Ops
import FormalEVM.Market.Code

namespace FormalEVM.Market
open World.Execution

/-- The tactic supplies closed opcode, immediate and jump destination
    checks for a span. Only the individual ReadPath lemmas enter proofs. -/
scoped syntax "walk " term,+ : tactic

open Lean in
macro_rules
  | `(tactic| walk $ops:term,*) => do
    let mut steps := #[]
    for op in ops.getElems do
      let check ← match op with
        | `($id:ident $n:term) =>
          let th := mkIdent (`FormalEVM.World.Execution.ReadPath ++ id.getId)
          `(term| $th $n (by decide +kernel) (by decide +kernel) (by simp <;> omega))
        | `($id:ident) =>
          let th := mkIdent (`FormalEVM.World.Execution.ReadPath ++ id.getId)
          if [`jump,`branch].contains id.getId then
            `(term| $th (by decide +kernel) (by rw [destinations]; decide) (by simp <;> omega))
          else
            `(term| $th (by decide +kernel) (by simp <;> omega))
        | _ => Macro.throwErrorAt op "expected a ReadPath operation"
      steps := steps.push (← `(tactic| refine ReadPath.first $check (by decide) ?_))
    `(tactic| ($[$steps:tactic]*))

end FormalEVM.Market
