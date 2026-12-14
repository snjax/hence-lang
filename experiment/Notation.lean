import Lean
import generated.ABI

-- The legacy arithmetic examples for Uni and Curve.
macro "invariant " n:ident args:bracketedBinder* " := " b:term : command =>
  `(def $n $args* : Prop := $b)
macro "action " n:ident args:bracketedBinder* " := " b:term : command =>
  `(def $n $args* : Prop := $b)

def debit (balance amount : Nat) : Option Nat :=
  if amount ≤ balance then some (balance - amount) else none

def floorOf (q num den : Nat) : Prop :=
  0 < den ∧ q * den ≤ num ∧ num < (q + 1) * den

def above (q num den : Nat) : Prop :=
  0 < den ∧ num < q * den ∧ q * den ≤ num + den


namespace Delta
def atKey [DecidableEq α] (a : α) (items : List (α × Nat)) : Nat :=
  (items.map (fun (k,n) => if a = k then n else 0)).sum

-- Combine all debits before credits. Aliases share a budget.
def valid [DecidableEq α] (b c : α → Nat) (outflow inflow : List (α × Nat)) :=
  ∀ a, atKey a outflow ≤ b a ∧ c a + atKey a outflow = b a + atKey a inflow

@[simp] theorem pair [DecidableEq α] (b c : α → Nat) (s d : α) (v w : Nat) :
    valid b c [(s,v)] [(d,w)] ↔
    v ≤ b s ∧ ∀ a, c a + (if a = s then v else 0) = b a + (if a = d then w else 0) := by
  simp only [valid, atKey, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  constructor
  · intro h
    exact ⟨by simpa using (h s).1, fun a => (h a).2⟩
  · rintro ⟨h, eq⟩ a
    refine ⟨?_, eq a⟩
    by_cases t : a = s <;> simp [t, h]
end Delta
