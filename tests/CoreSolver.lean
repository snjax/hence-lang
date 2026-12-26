import Hence.Core.Tactic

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
solver_skips products ∀ x : Nat, x ^ 9 = x ^ 8 * x
-- a factor can be zero
solver_proves products ∀ x y : Nat, x * y = 0 → x = 0 ∨ y = 0
solver_refutes products ∀ x y : Nat, x * y = 0 → x = 0
solver_refutes products ∀ x y z : Nat, x * y = x * z → y = z
solver_refutes products ∀ x y : Nat, y ≤ x * y
-- a difference below zero is zero, also as a factor
solver_proves products ∀ x y z : Nat, z ≤ y → x * (y - z) + x * z = x * y
solver_refutes products ∀ x y z : Nat, x * (y - z) + x * z = x * y
-- a quotient of a product and a product with a quotient are rounded down, and nothing divides by an unknown
solver_proves products ∀ x y : Nat, x * y / 3 * 3 ≤ x * y
solver_refutes products ∀ x y : Nat, x * y / 3 * 3 = x * y
solver_proves products ∀ x y : Nat, x * (y / 3) ≤ x * y / 3
solver_refutes products ∀ x y : Nat, x * (y / 3) = x * y / 3
solver_skips products ∀ x y : Nat, 0 < y → x * y / y = x
-- two words can multiply to more than one, two halves cannot
solver_proves products ∀ x y : Nat, x < 340282366920938463463374607431768211456 → y < 340282366920938463463374607431768211456 → x * y < 115792089237316195423570985008687907853269984665640564039457584007913129639936
solver_refutes products ∀ x y : Nat, x < 115792089237316195423570985008687907853269984665640564039457584007913129639936 → y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 → x * y < 115792089237316195423570985008687907853269984665640564039457584007913129639936
solver_refutes products ∀ x y : Nat, x < 115792089237316195423570985008687907853269984665640564039457584007913129639936 → y < 115792089237316195423570985008687907853269984665640564039457584007913129639936 → x * y % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = x * y
-- odd powers
solver_proves products ∀ x y : Nat, x ≤ y → x ^ 3 ≤ y ^ 3
solver_refutes products ∀ x y : Nat, (x - y) ^ 3 + y ^ 3 = x ^ 3
solver_refutes products ∀ x : Nat, x ^ 5 ≤ x ^ 4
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

/-! What no rule closes and no numbers refute goes to the solvers with its products. `m` units for `v` paid into a pot with `A` and
`T` units, of which there are at most a million for each part of the pot, and the way back. -/
example (A T m v : Nat) (h : m * (A+1) ≤ v * (T+10^6)) (k : v * (T+10^6) < (m+1) * (A+1)) (i : T ≤ 10^6*A) (l : A + v ≤ 10^27) :
    T + m ≤ 10^6 * (A+v) := by core_arith
example (A T p u : Nat) (h : p * (T+10^6) ≤ u * (A+1)) (i : T ≤ 10^6*A) (l : u ≤ T) (q : p ≤ A) : T - u ≤ 10^6 * (A-p) := by core_arith
-- the same amounts as quotients by an unknown number
example (A T v : Nat) (i : T ≤ 10^6*A) (l : A + v ≤ 10^27) : (10^6*v + v*T) / (1 + A) + T ≤ 10^6 * (v+A) := by core_arith
example (A T u : Nat) (i : T ≤ 10^6*A) (l : u ≤ T) (q : u*(A+1) / (T+10^6) ≤ A) : T - u ≤ 10^6 * (A - u*(A+1) / (T+10^6)) := by core_arith
-- What is false stays open.
/-- error: core_arith: the condition is false for v = 1, T = 0, A = 0 -/
#guard_msgs (substring := true) in
example (A T v : Nat) (i : T ≤ 10^6*A) (l : A + v ≤ 10^27) : ((10^6+1)*v + v*T) / (1 + A) + T ≤ 10^6 * (v+A) := by core_arith

-- The name of an axiom is no proof: the solver must have answered in this run.
axiom Hence.Core._z3.q1_1 : False
elab "solver_disowns " x:ident : command => Command.liftCoreM do
  if ← Solver.justified x.getId then throwError "{x.getId} is taken for an answer of the solver"
solver_disowns Hence.Core._z3.q1_1
