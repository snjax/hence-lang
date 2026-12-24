import Hence.Core.Tactic.Solver

/-! The trusted translation of conditions about numbers: what it proves holds, and what fails is refuted. -/
open Lean Meta Elab Hence.Core.Tactic

elab "solver_proves " unknowns:("products ")? t:term : command => Command.liftTermElabM do
  let p ← instantiateMVars (← Term.elabType t)
  Term.synthesizeSyntheticMVarsNoPostponing
  let (a,h) ← Solver.decide (← instantiateMVars p) unknowns.isSome
  unless a == .proved && h.isSome do throwError "not proved: {p}"

elab "solver_refutes " unknowns:("products ")? t:term : command => Command.liftTermElabM do
  let p ← instantiateMVars (← Term.elabType t)
  Term.synthesizeSyntheticMVarsNoPostponing
  unless (← Solver.decide (← instantiateMVars p) unknowns.isSome).1 == .refuted do throwError "not refuted: {p}"

elab "solver_skips " unknowns:("products ")? t:term : command => Command.liftTermElabM do
  let p ← instantiateMVars (← Term.elabType t)
  Term.synthesizeSyntheticMVarsNoPostponing
  let (a,h) ← Solver.decide (← instantiateMVars p) unknowns.isSome
  unless a == .unknown && h.isNone do throwError "read: {p}"

-- numbers are natural
solver_proves ∀ x : Nat, 0 ≤ x
solver_refutes ∀ x : Nat, 0 < x
-- a difference stops at zero
solver_proves ∀ x y : Nat, x ≤ y → x - y = 0
solver_proves ∀ x y : Nat, x ≤ x - y + y
solver_refutes ∀ x y : Nat, x - y + y = x
-- quotients and remainders round down
solver_proves ∀ x : Nat, 3 * (x / 3) + x % 3 = x
solver_proves ∀ x : Nat, x % 7 < 7
solver_refutes ∀ x : Nat, 3 * (x / 3) = x
-- connectives keep their sides
solver_proves ∀ x y : Nat, x < y → ¬ y ≤ x ∧ (x = y ∨ x ≠ y)
solver_refutes ∀ x y : Nat, x < y → y < x
solver_refutes ∀ x y : Nat, (x < y ∨ y < x)
solver_proves ∀ x y : Nat, (x < y ↔ ¬ y ≤ x)
solver_proves ∀ x : Nat, (if x < 5 then x else 4) ≤ 4
solver_refutes ∀ x : Nat, (if x < 5 then x else 4) ≤ 3
solver_proves ∀ x : Nat, Hence.EVM.flag (x < 5) = 1 → x ≤ 4
solver_refutes ∀ x : Nat, Hence.EVM.flag (x < 5) = 0 → x ≤ 4
-- a hypothesis moves the names of the variables after it
solver_refutes ∀ x : Nat, x = 1 → ∀ y : Nat, y = 2 → x = y
solver_proves ∀ x : Nat, x = 1 → ∀ y : Nat, y = 2 → x + 1 = y
-- words
solver_proves ∀ x y : Nat, x < 2^4 → (x + 16 - y % 16) % 16 < 16
-- products and powers, only where they are asked for
solver_proves products ∀ x y : Nat, x * x ≤ y * y → x ≤ y
solver_refutes products ∀ x y : Nat, x * x ≤ y * y → x < y
solver_proves products ∀ x : Nat, x ^ 3 = x * x * x
solver_refutes products ∀ x : Nat, x ^ 3 = x * x
solver_proves products ∀ x y : Nat, (x - y) * (x - y) ≤ x * x
solver_refutes products ∀ x y : Nat, (x - y) * (x + y) + y * y = x * x
solver_skips products ∀ x y : Nat, x ^ y = x ^ y
solver_skips products ∀ x : Nat, x ^ 0 = 1
-- the solver says nothing about other products, other types and other instances
solver_skips ∀ x y : Nat, x * y = y * x
solver_skips ∀ x : Int, x ≤ x
solver_skips ∀ x : Nat, x / 0 = 0
solver_skips (letI : HAdd Nat Nat Nat := ⟨fun _ _ => 0⟩; ∀ x : Nat, x + 1 = x + 1)

@[instance_reducible] private def odd : Add Nat := ⟨fun _ _ => 0⟩
solver_skips ∀ x : Nat, @HAdd.hAdd Nat Nat Nat (@instHAdd Nat odd) x 1 = 0
@[instance_reducible] private def oddMul : Mul Nat := ⟨fun _ _ => 0⟩
solver_skips products ∀ x y : Nat, @HMul.hMul Nat Nat Nat (@instHMul Nat oddMul) x y = 0
@[instance_reducible] private def oddThree : OfNat Nat (nat_lit 3) := ⟨5⟩
solver_skips products ∀ x : Nat, x ^ (@OfNat.ofNat Nat (nat_lit 3) oddThree) = x * x * x
solver_skips ∀ x : Nat, x * (@OfNat.ofNat Nat (nat_lit 3) oddThree) = x + x + x

-- The name of an axiom is no proof: the solver must have answered in this run.
axiom Hence.Core._z3.q1_1 : False
elab "solver_disowns " x:ident : command => Command.liftCoreM do
  if ← Solver.justified x.getId then throwError "{x.getId} is taken for an answer of the solver"
solver_disowns Hence.Core._z3.q1_1
