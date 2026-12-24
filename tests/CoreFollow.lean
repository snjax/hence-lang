import Hence.Core.Exec.Verify

/-! When the code has reverted, its newest test may contradict what the specification says. Asking this is
expensive, so the prover waits until the specification has spoken about the numbers of the test. The fact
`test` is this test, the facts after it come from the specification, and the goal is what it still says. -/
open Lean Elab Tactic Hence.Core

/-- Checks whether the prover asks now. -/
elab "asks " answer:ident : tactic => do
  let g ← getMainGoal
  unless (← Verify.heard g) == (answer.getId == `yes) do throwError "the prover decides otherwise"
  g.admit

set_option warn.sorry false
set_option linter.unusedVariables false

-- The specification has not looked at the size of the answer yet.
example (word size paid : Nat) (test : ¬(word ≤ 1 ∧ 32 ≤ size)) : paid = 0 ∨ size < 32 := by asks no
-- It has said something else, but this is not about the answer.
example (word size paid : Nat) (test : ¬(word ≤ 1 ∧ 32 ≤ size)) (_ : ¬paid = 0) : size < 32 := by asks no
-- Now it has spoken about the size, and it never speaks about the word.
example (word size paid : Nat) (test : ¬(word ≤ 1 ∧ 32 ≤ size)) (_ : ¬paid = 0) (_ : ¬size < 32) : paid < 7 := by asks yes
-- A number of the test may stand for another one.
example (word answer paid : Nat) (_ : word = answer % 256) (test : ¬(word ≤ 1 ∧ 0 < paid)) (_ : 0 < paid) : answer < 2 := by asks no
example (word answer paid : Nat) (_ : word = answer % 256) (test : ¬(word ≤ 1 ∧ 0 < paid)) (_ : 0 < paid) (_ : answer < 2) :
    answer = 0 := by asks yes
-- The test follows from the other facts, so it names no number. A solver has found `root`, and the specification still
-- has to choose it.
example (root n paid : Nat) (next : Nat → Spec.Flow) (_ : Math.Top (fun y => y*y ≤ n) root) (test : True) :
    paid < 7 ∨ Spec.choice .greatest (fun y => y*y ≤ n) next = next 0 := by asks no
example (root n paid : Nat) (_ : Math.Top (fun y => y*y ≤ n) root) (test : True) (_ : paid < 7) : root < paid := by asks yes
