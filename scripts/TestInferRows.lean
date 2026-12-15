import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.InferRows

namespace TestInferRows
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure Meter where
  amount : Nat

def slots (s : Meter) := [s.amount]
def units (n : Nat) := n * 2
def cap (n : Nat) := min n 10

def methods : List (Endpoint Meter) := api (s, msg) {
  view total() : uint256 => units s.amount
  external put(n : uint256) => update s { amount = cap (units n) }
  view current() : uint256 => s.amount
  external load(n : uint256) => update s { amount = units n }
  view limited() : uint256 => cap (units s.amount)
}

-- The same helper appears in views and actions. Selection is independent
-- of the public name, argument name and position in the API.
#guard (infer_rows methods using slots views_with [units] without_refs []) == [0,4]
#guard (infer_rows methods.reverse using slots actions_with [units] without_refs [cap]) == [1]
#guard (infer_rows methods using slots actions_with [units,cap] without_refs []) == [1]
#guard (infer_rows methods using slots views_with [] without_refs [units]) == [2]
#guard (infer_rows methods using slots views_with [cap] without_refs [units]) == []
#guard (infer_rows methods.reverse using slots views_with [units,cap] without_refs []) == [0]

end TestInferRows
