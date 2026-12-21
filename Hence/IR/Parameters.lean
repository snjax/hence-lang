import Hence.DSL.Core

namespace Hence.IR.Parameters
open Hence.DSL

/- Untrusted specialization hints. Inspect arithmetic checks and results
   only. Reject a candidate unless the complete instantiated contract
   (including effects, notices, ABI and invariants) is identical. -/
private def literals : Expr → List Nat
  | .lit n => [n]
  | .field _ a => literals a
  | .add a b | .sub a b | .mul a b | .div a b | .eq a b | .lt a b | .le a b | .ne a b
  | .boundary _ a b | .relation _ a b => literals a ++ literals b
  | _ => []

private def samples (c : Contract) : List Nat := c.methods.flatMap fun m =>
  literals m.result ++ m.body.flatMap fun r =>
    match r.clause with
    | .check e => literals e
    | _ => []

/-- For direct literal parameters, evaluating the family at i and i+1
    distinguishes each hole from every constant without reserving a
    sentinel UInt. A missing sample or a changed shape fails closed. -/
def infer (actual : Contract) (arity : Nat) (build : (Nat → Nat) → Contract) :
    Option (List Nat) := do
  let first := samples (build id)
  let second := samples (build (· + 1))
  let values := samples actual
  guard (values.length == first.length && first.length == second.length)
  let pairs := (first.zip (second.zip values)).filterMap fun (i,j,v) =>
    if i == j then none else some (i,v)
  let params ← (List.range arity).mapM fun i => pairs.lookup i
  guard (actual == build (fun i => params[i]?.getD 0))
  return params

end Hence.IR.Parameters
