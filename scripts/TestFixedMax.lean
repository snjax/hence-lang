import FormalEVM.DSL.Fixed.CheckedMax
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.IR.Auto.InferUpdates

open FormalEVM DSL.Fixed DSL.Fixed.Concise

namespace TestFixedMax

def left (x y net : Nat) : Flow Nat := do
  let q ← checkedMax (q * (x * 1000 + net) ≤ net * y)
  return q

def surface (x y net : Nat) : Flow Nat := do
  let q ← checkedMax (q ≤ y ∧ x * 1000 * y ≤ (x * 1000 + net) * (y - q))
  return q

def reversed (x y net : Nat) : Flow Nat := do
  let q ← checkedMax (q ≤ y ∧ (x * 1000 + net) * (y - q) ≥ (x * 1000) * y)
  return q

def right (x y net : Nat) : Flow Nat := do
  let q ← checkedMax (((x * 1000 + net) * (q)) ≤ net * y)
  return q

def explicit (x y net : Nat) : Flow Nat := do
  let n ← DSL.Checked.mul net y
  let scaled ← DSL.Checked.mul x 1000
  let d ← DSL.Checked.add scaled net
  let q ← DSL.Checked.div n d
  return q

example : left = explicit := rfl
example : surface = explicit := rfl
example : reversed = explicit := rfl
-- A 257-bit invariant product does not require a 257-bit EVM operation.
#guard (surface 1 (2^255) 1) matches .done _
#guard (surface 0 17 2) matches .done 17
#guard (surface 0 17 0) matches .fail
#guard (surface 2 (2^255) 2) matches .fail
example : right = explicit := rfl
#guard (left 10 100 997) matches .done 9
#guard (left 1 0 997) matches .done 0
#guard (left 0 0 0) matches .fail
#guard (left 1 (2^255) 2) matches .fail
#guard (right (2^255) 1 1) matches .fail
#guard (right 1 1 (2^256 - 1)) matches .fail

-- The binding shadows the old q only after computing the quotient. A field
-- named q is a separate operand. No helper names capture the user's locals.
structure Data where q : Nat

def shadow (s : Data) (n d q : Nat) : Option Nat := do
  let old := q
  let q ← checkedMax (q * (d - s.q) ≤ n / 2)
  return q + old

#guard shadow ⟨2⟩ 29 5 10 == some 14
#guard shadow ⟨5⟩ 29 5 10 == none
#guard shadow ⟨6⟩ 29 5 10 == none

-- Verify the actual compiler can discover three separate arithmetic steps.
contract Scale (s, _msg) {
  state last : Nat
  external compute(x : uint256, y : uint256) => do
    let q ← checkedMax (q * (x + 1) ≤ x * y)
    update s {last = q}
}

def slots (s : Scale.State) := [s.last]
def plans := infer_updates Scale.methods using slots
#guard match plans with
  | [{tests := [.mul (.arg 0) (.arg 1), .add (.arg 0) (.lit 1), .div (.temp 0) (.temp 1)],
      writes := [(0, .temp 2)], ..}] => true
  | _ => false

-- Reject unknowns on both sides, non-linear occurrences, malformed relations
-- and unchecked expressions, even if an outer q would otherwise elaborate.
section
variable (q : Nat)

#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q * 2 ≤ q + 1); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q * (q + 1) ≤ 10); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q * q ≤ 10); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (2 * 3 ≤ 10); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q * 2 < 10); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q * 3 ≤ Nat.succ 10); pure q : Flow Nat)

#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q ≤ 5 ∧ 2 * 5 ≤ (3 + 1) * (5 - q)); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q ≤ 6 ∧ 2 * 5 ≤ (2 + 1) * (5 - q)); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q ≤ 5 ∧ 2 * 5 ≤ (2 + 1) * (6 - q)); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q ≤ 5 ∧ 2 * 5 ≤ (2 + q) * (5 - q)); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (q ≤ 5 ∧ 2 * 5 ≤ (2 + 1) * (5 - 2)); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMax (2 * 5 ≤ (2 + 1) * (5 - q)); pure q : Flow Nat)

end
end TestFixedMax
