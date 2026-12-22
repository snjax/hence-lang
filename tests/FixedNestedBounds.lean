import Hence.DSL.Fixed.Bounds

/-! A batch of reads may be elaborated as a single nested producer.
Carry the facts for every returned component across the join. -/
namespace Hence.TestNestedBounds
open DSL.Fixed

def combined (x y : Flow Nat) : Flow (Nat × Nat) := do
  return (← x, ← y)

def lifted (x y : Flow Nat) : Flow Nat := do
  let p ← combined x y
  return p.2

example (x y : Flow Nat) (hx : Flow.All InWord x) (hy : Flow.All InWord y) :
    Flow.All InWord (lifted x y) := by
  unfold lifted combined
  fail_if_success (derive_bounds [hx] <;> assumption)
  derive_bounds [hx, hy] <;> assumption

def collect (read : Nat → Flow Nat) : Nat → Nat → List Nat → Flow (List Nat)
  | 0, _, xs => pure xs
  | n+1, i, xs => do
    let y ← read i
    collect read n (i+1) (y :: xs)

def save (read : Nat → Flow Nat) : Flow (List Nat) := do
  let result ← collect read 3 0 []
  pure (0 :: result)

example {read} (h : ∀ i, Flow.All InWord (read i)) :
    Flow.All (fun a => ∀ x ∈ a, InWord x) (save read) := by
  simp only [save, collect]
  derive_bounds [h _]
  simp_all [InWord] <;> omega

-- Prefer an existing bound for the complete producer.
example (x : Flow Nat) (k : Nat → Flow Nat) (bound : Flow.All InWord (x >>= k)) :
    Flow.All InWord ((x >>= k) >>= fun a => pure a) := by
  derive_bounds [bound] <;> assumption

end Hence.TestNestedBounds
