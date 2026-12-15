import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.InferDeposit
import FormalEVM.IR.Auto.InferImbalance

namespace TestInferUintAction
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure State where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def slots (s : State) := [s.a, s.b, s.c, s.d]

def methods : List (Endpoint State) := api (s, msg) {
  external scalar(n : uint256) => update s { a = n }
  external grouped(first : uint256, pair : uint256[2], last : uint256) =>
    update s { a = pair[1], b = first, c = last, d = pair[0] }
  external payee(who : address) => update s { a = who }
  external recipients(n : uint256, who : address[2]) => update s { a = n, b = who[1] }
  external flagged(n : uint256, flags : bool[2]) => update s { a = n }
  view current() : uint256 => s.a
}

def scalarPlan := infer_payout methods selecting [0] using slots
def groupedPlan := infer_payout methods selecting [1] using slots
#guard scalarPlan.post.writes == [(0,.arg 0)]
#guard groupedPlan.post.header.canonical == "grouped(uint256,uint256[2],uint256)"
#guard groupedPlan.post.writes == [(0,.arg 2),(1,.arg 0),(2,.arg 3),(3,.arg 1)]

-- Even when both argument types decode to Nat, only uint256 is accepted.
/-- error: expected uint256 words in action calldata -/
#guard_msgs in
def badScalar := infer_payout methods selecting [2] using slots

/-- error: expected uint256 words in action calldata -/
#guard_msgs in
def badVector := infer_deposit methods selecting [3] using slots with_kernels Nat.add, Nat.mul, Nat.div

/-- error: expected uint256 words in action calldata -/
#guard_msgs in
def badUnused := infer_imbalance methods selecting [4] using slots with_kernels Nat.add, Nat.mul

/-- error: expected a Fixed action -/
#guard_msgs in
def badView := infer_payout methods selecting [5] using slots

-- Raw endpoints can bypass the syntax check for empty fixed arrays.
def emptyVector : List (Endpoint State) :=
  [action "empty" [.vector .uint 0] fun s _ _ => Flow.done {state := {s with a := 1}}]

/-- error: expected a nonempty Fixed vector -/
#guard_msgs in
def badEmpty := infer_payout emptyVector selecting [0] using slots

end TestInferUintAction
