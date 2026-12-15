import FormalEVM.DSL.Source.Work

/-! Opt-in range checks on scalar *results*. Expressions and storage
parameters keep their Nat semantics, including partial subtraction.
This pass runs after transition expansion, once per external entry.
No new clause, expression or bytecode primitive is needed. -/
namespace FormalEVM.DSL.Source.Storage

/-- Follow Equation.known: use the assigned base (or the entry value),
cover every debit out of that base, then add all credits. An oversized
intermediate base is allowed. A single check on the last write also
keeps the static effect barrier and the order of earlier errors. -/
private def check (rules : List Rule) (name : String) (guards : List Expr)
    (creation : Bool) : Parsing (Option Rule) := do
  let mut base := none
  let mut minus := []
  let mut plus := []
  for r in rules do
    let .write (.scalar key) change := r.clause | continue
    if key != name then continue
    unless r.guards == guards do
      throw ("writes to uint256 " ++ name ++ " must have identical guards")
    match change with
    | .assign rhs =>
      if base.isSome then throw ("multiple assignments to uint256 " ++ name)
      base := some rhs
    | .debit rhs => minus := rhs :: minus
    | .credit rhs => plus := rhs :: plus
    | .unknown | .constrain .. =>
      throw ("uint256 " ++ name ++ " needs a determined result, use a local let for rounding")
  let left := minus.reverse.foldl Expr.sub (base.getD (.scalar name))
  let result := plus.reverse.foldl Expr.add left
  -- Method.execute validates every constructor argument at its ABI
  -- boundary. Keep the simple constructor AST for literal/argument copies.
  if creation then
    match result with
    | .arg _ => return none
    | .lit n => if n < 2^256 then return none
    | _ => pure ()
  let fits := Expr.sub (.lit (2^256 - 1)) result
  for g in guards do Work.expression g
  Work.expression fits
  return some ⟨guards,.check fits⟩

/-- A syntactically shared guard ensures that either the complete
equation is active or none of its writes/checks run. A disabled branch
does not evaluate its operands. Preserve the existing expansion limits. -/
def checked (names : List String) (rules : List Rule) (creation := false) : Parsing (List Rule) := do
  if names.isEmpty then return rules
  let mut pending := names
  let mut result := []
  for r in rules.reverse do
    if let .write (.scalar key) _ := r.clause then
      if pending.contains key then
        if let some bound ← check rules key r.guards creation then result := bound :: result
        pending := pending.erase key
    result := r :: result
  unless result.length ≤ 128 do throw "checked transition exceeds 128 clauses"
  return result

def methods (names : List String) (ms : List (Method × Bool)) : Parsing (List (Method × Bool)) := do
  if names.isEmpty then return ms
  ms.mapM fun (m,word) => do
    return ({m with body := ← checked names m.body}, word)

end FormalEVM.DSL.Source.Storage
