import Hence.DSL.Core

/- Limit expansion work before type checking or serializing the generated tree.
   The budget is shared across all declarations and methods of a unit,
   including its constructor, transition bodies and inlined arguments. -/
namespace Hence.DSL.Source

abbrev Parsing := StateT Nat (Except String)

/-- Includes repeated use of previously expanded code. The historical
    three-asset stable pool spends about 106,300 units. -/
def Work.limit := 131072

def runParser {α : Type} (p : Parsing α) := p.run' Work.limit

namespace Work

/-- Traverse even shared subterms per occurrence. Threading a remaining
    budget bounds the work for doubling chains before building a tree
    for the checker, JSON export or code generator. -/
private def walk (n : Nat) (e : Expr) : Option Nat := do
  if n == 0 then none else
    match e with
    | .field _ x => walk (n-1) x
    | .add x y | .sub x y | .mul x y | .div x y | .relation _ x y
    | .eq x y | .ne x y | .lt x y | .le x y | .boundary _ x y =>
      walk (← walk (n-1) x) y
    | _ => some (n-1)
termination_by structural e

/-- Kernel reduction can reuse the size of each shared subtree. Both
    occurrences still count, including a repeated inlined argument. -/
private def cost (e : Expr) : Nat :=
  match e with
  | .field _ x => cost x + 1
  | .add x y | .sub x y | .mul x y | .div x y | .relation _ x y
  | .eq x y | .ne x y | .lt x y | .le x y | .boundary _ x y =>
    cost x + cost y + 1
  | _ => 1
termination_by structural e

private def spend (n k : Nat) : Option Nat :=
  if k ≤ n then some (n - k) else none

/-- Count every occurrence against the remaining work allowance. -/
def budget (n : Nat) (e : Expr) : Option Nat := spend n (cost e)

private theorem spend_pair (n x y : Nat) :
    (do spend (← spend n x) y) = spend n (x + y) := by
  by_cases h : x ≤ n
  · simp [spend, h, Nat.sub_sub, show y ≤ n - x ↔ x + y ≤ n by omega]
  · simp [spend, h, show ¬x + y ≤ n by omega]

private theorem spend_next (n x : Nat) :
    spend (n+1) (x+1) = spend n x := by simp [spend]

/-- Keep the early-exit walk in every executable parser. The kernel
    checks the equivalence once for arbitrary inputs and budgets. -/
@[csimp] private theorem budget_eq_walk : budget = walk := by
  funext n e
  symm
  unfold budget
  induction e generalizing n <;> cases n <;>
    simp_all [cost, walk, spend_next, spend_pair] <;> simp [spend]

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
end Hence.DSL.Source
