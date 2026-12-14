import FormalEVM.DSL.Core

/- Limit expansion work before type checking or serializing the generated tree.
   The budget is shared across all declarations and methods of a unit,
   including its constructor, transition bodies and inlined arguments. -/
namespace FormalEVM.DSL.Source

abbrev Parsing := StateT Nat (Except String)

/-- Includes repeated use of previously expanded code. The historical
    three-asset stable pool spends about 106,300 units. -/
def Work.limit := 131072

def runParser {α : Type} (p : Parsing α) := p.run' Work.limit

namespace Work

/-- Traverse even shared subterms per occurrence. Threading a remaining
    budget bounds the work for doubling chains before building a tree
    for the checker, JSON export or code generator. -/
def budget (n : Nat) (e : Expr) : Option Nat := do
  if n == 0 then none else
    match e with
    | .field _ x => budget (n-1) x
    | .add x y | .sub x y | .mul x y | .div x y | .relation _ x y
    | .eq x y | .ne x y | .lt x y | .le x y | .boundary _ x y =>
      budget (← budget (n-1) x) y
    | _ => some (n-1)
termination_by structural e

private def exhausted := s!"expanded contract exceeds {limit} work units"

def step : Parsing Unit
  | 0 => .error exhausted
  | n+1 => .ok ((),n)

/-- Charge an occurrence, including expressions introduced by let or
    parameter substitution. Repeated subtrees count each time they occur. -/
def expression (e : Expr) : Parsing Unit := fun n =>
  match budget n e with
  | some left => .ok ((),left)
  | none => .error exhausted

end Work
end FormalEVM.DSL.Source
