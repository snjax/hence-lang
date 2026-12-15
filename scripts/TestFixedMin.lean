import FormalEVM.DSL.Fixed.CheckedMax
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.IR.Auto.InferUpdates

open FormalEVM DSL.Fixed DSL.Fixed.Concise
namespace TestFixedMin

-- The second factor may be the answer. Both forms agree with the operation
-- in Checked.divUp_least, which also rules out failure for valid words.
def right (n d : Nat) : Option Nat := do
  let q ← checkedMin (n ≤ (d) * (q))
  return q

example : right = DSL.Checked.divUp := rfl

def top := 2^256 - 1
#guard right 0 0 == none
#guard right 1 0 == none
#guard right 0 top == some 0
#guard right 1 top == some 1
#guard right 30 5 == some 6
#guard right 31 5 == some 7
#guard right top top == some 1
#guard right top 1 == some top
#guard right top 2 == some (2^255)
#guard right (top - 1) top == some 1

-- Hygienic temporaries must not capture user names.
def mixed (numerator denominator base : Nat) : Flow (Nat × Nat) := do
  let q ← checkedMin (numerator * base ≤ q * (denominator + 1))
  return (q, numerator + denominator + base)

#guard (mixed 7 4 3) matches .done (5,14)
#guard (mixed top 1 2) matches .fail
#guard (mixed 0 top 1) matches .fail

-- Inspect precisely the operations the compiler recovered. The numerator
-- and denominator each have one checked evaluation and supply reusable temps.
contract Interest (s, _msg) {
  state due : Nat
  external accrue(amount : uint256, units : uint256) => do
    let q ← checkedMin (amount * 1000 ≤ (units + 1) * q)
    update s {due = q}
}

def slots (s : Interest.State) := [s.due]
def plans := infer_updates Interest.methods using slots
#guard match plans with
  | [{tests := [
        .mul (.arg 0) (.lit 1000), .add (.arg 1) (.lit 1),
        .div (.temp 0) (.temp 1), .mul (.temp 2) (.temp 1),
        .sub (.temp 0) (.temp 3), .add (.temp 4) (.lit 1),
        .div (.lit 1) (.temp 5), .sub (.lit 1) (.temp 6), .add (.temp 2) (.temp 7)],
      writes := [(0, .temp 8)], ..}] => true
  | _ => false

section
variable (q : Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMin (q * 2 ≤ 4); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMin (q + 1 ≤ q * 4); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMin (5 ≤ q * (q + 1)); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMin (5 ≤ q * Nat.succ 2); pure q : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let q ← checkedMin (Nat.succ 4 ≤ q * 2); pure q : Flow Nat)
end

end TestFixedMin
