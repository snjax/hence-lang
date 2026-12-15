import FormalEVM.IR.Auto.InferChoiceQueries
import FormalEVM.DSL.Fixed.Read

namespace TestInferQueryRows
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed
set_option maxHeartbeats 2000000

structure State where
  base : Nat
  peer : Nat

def slots (s : State) := [s.base, s.peer]
def moved (s : State) := [s.peer, s.base]

def scale (x : Nat) := DSL.Checked.mul x 3
def adjust (x y : Nat) := DSL.Checked.add x y
def renamed (s : State) (n : Nat) : Flow Nat := do
  return ← adjust (← scale s.base) n

def methods : List (Endpoint State) := api (s, msg) {
  view initial() : uint256 => do return ← scale s.base
  view first(n : uint256) : uint256 => renamed s n
  external reset(n : uint256) => do
    let v ← scale n
    update s { base = v }
  view second() : uint256 => do
    let n ← scale s.base
    let price ← readWord s.peer "price" []
    return ← DSL.Checked.mul n price
  view third(n : uint256, up : bool) : uint256 => do
    let x ← if up then DSL.Checked.add s.base n else DSL.Checked.sub s.base n
    let y ← scale x
    let price ← readWord s.peer "price" []
    return ← DSL.Checked.mul y price
  view fourth(n : uint256) : uint256 => do return ← adjust n s.base
  view stored() : uint256 => s.base
  view justRead() : uint256 => readWord s.peer "price" []
  view invalid(n : uint256) : uint256 => do
    let _ ← scale s.base
    return ← adjust s.base n
  view noBarrier(n : uint256) : uint256 => do
    let y ← scale n
    return ← DSL.Checked.div s.base y
  view asymmetric(n : uint256, up : bool) : uint256 => do
    let y ← scale n
    if up then return y
    return ← DSL.Checked.div y (← readWord s.peer "price" [])
}

def plain := infer_query_rows methods using slots kernels [adjust] preparing [scale]
def mixed := infer_mixed_query_rows methods using slots kernels [scale]
def choice := infer_choice_query_rows methods using slots kernels [scale]
#guard plain == [1,5]
#guard mixed == [3]
#guard choice == [4]
#guard (infer_query_rows methods using slots kernels [adjust]) == [5]
#guard (infer_query_rows methods using slots kernels [scale]) == [0]
#guard (infer_query_rows methods.reverse using moved kernels [adjust] preparing [scale]) == [5,9]
#guard (infer_mixed_query_rows methods.reverse using moved kernels [scale]) == [7]
#guard (infer_choice_query_rows methods.reverse using moved kernels [scale]) == [6]

-- The selected indices are accepted by the existing strict producers.
#guard (infer_queries methods selecting plain using slots kernels [scale,adjust]).map (·.name) ==
  ["first","fourth"]
#guard (infer_mixed_queries methods selecting mixed using slots kernels [scale]).map (·.name) == ["second"]
#guard (infer_choice_queries methods selecting choice using slots kernels [scale]).map (·.name) == ["third"]

-- Discovery must yield exactly the same plans as strict selection, not
-- merely accept the same endpoints. Compare all call operands and branches.
def prices := infer_queries methods using slots kernels [adjust] preparing [scale]
def reading := infer_mixed_queries methods using slots kernels [scale]
def estimate := infer_choice_queries methods using slots kernels [scale]
#guard prices.rows == plain && reading.rows == mixed && estimate.rows == choice
#guard Lean.toJson prices.plans ==
  Lean.toJson (infer_queries methods selecting prices.rows using slots kernels [scale,adjust])
#guard Lean.toJson reading.plans ==
  Lean.toJson (infer_mixed_queries methods selecting reading.rows using slots kernels [scale])
#guard Lean.toJson estimate.plans ==
  Lean.toJson (infer_choice_queries methods selecting estimate.rows using slots kernels [scale])
#guard (infer_queries methods using slots kernels [adjust]).rows == [5]
def reordered := infer_queries methods.reverse using moved kernels [adjust] preparing [scale]
#guard reordered.rows == [5,9] && reordered.plans.map (·.name) == ["fourth","first"]

-- Optional probes can be empty. Requiring the corresponding plans must fail.
#guard (infer_query_rows (methods.take 1) using slots kernels [adjust]).isEmpty
#guard (infer_mixed_query_rows (methods.take 1) using slots kernels [scale]).isEmpty
#guard (infer_choice_query_rows (methods.take 1) using slots kernels [scale]).isEmpty
/-- error: no compatible query for FormalEVM.IR.Auto.PureQuery.Plan with the supplied kernels -/
#guard_msgs in
#check (infer_queries (methods.take 1) using slots kernels [adjust])
/-- error: no compatible query for FormalEVM.IR.Auto.MixedQuery.Plan with the supplied kernels -/
#guard_msgs in
#check (infer_mixed_queries (methods.take 1) using slots kernels [scale])
/-- error: no compatible query for FormalEVM.IR.Auto.ChoiceQuery.Plan with the supplied kernels -/
#guard_msgs in
#check (infer_choice_queries (methods.take 1) using slots kernels [scale])

#guard_msgs (drop info) in
#check_failure (infer_queries methods selecting [1,8] using slots kernels [scale,adjust])
#guard_msgs (drop info) in
#check_failure (infer_mixed_queries methods selecting [3,6] using slots kernels [scale])
#guard_msgs (drop info) in
#check_failure (infer_choice_queries methods selecting [4,3] using slots kernels [scale])

end TestInferQueryRows
