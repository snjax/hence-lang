namespace FormalEVM.DSL.Property

/-- The requested order is part of the statement, independently of the proof
generator. Reversal works for unbounded Nat observables without subtraction. -/
inductive Order where
  | nondecreasing
  | nonincreasing
  | constant

def Order.holds : Order → Nat → Nat → Prop
  | .nondecreasing, x, y => x ≤ y
  | .nonincreasing, x, y => y ≤ x
  | .constant, x, y => x = y

end FormalEVM.DSL.Property
