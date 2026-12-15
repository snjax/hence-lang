import FormalEVM.DSL.Source.Work

/-! Opt-in range checks on scalar *results*. Expressions and storage
parameters keep their Nat semantics, including partial subtraction.
This pass runs after transition expansion, once per external entry.
No new clause, expression or bytecode primitive is needed. -/
namespace FormalEVM.DSL.Source.Storage

/-- Follow Equation.known: use the assigned base (or the entry value),
cover every debit out of that base, then add all credits. An oversized
intermediate base is allowed. The guards select the active equation. -/
private def check (changes : List Change) (name : String) (guards : List Expr)
    (creation : Bool) : Parsing (Option Rule) := do
  if changes.isEmpty then return none
  let mut base := none
  let mut minus := []
  let mut plus := []
  for change in changes do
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

private abbrev Writes := List (List Expr × Change)

private inductive Arm where
  | split (yes no : Expr)
  | leaf (changes : List Change)

/-- Match the entry comparison tree of auto_ast.paths, restricted to the
    writes of one slot. Never inspect an inner guard under a false prefix.
    A repeated test or its complement needs no additional branch. -/
private def classify (writes : Writes) (facts : List Expr) : Parsing Arm := do
  let mut active := []
  for (guards,change) in writes do
    Work.step
    let mut enabled := true
    for g in guards do
      Work.expression g
      if facts.contains g then continue
      let opposite ← match g with
        | .eq x y => pure (.ne x y)
        | .ne x y => pure (.eq x y)
        | .le x y => pure (.lt y x)
        | .lt x y => pure (.le y x)
        | _ => throw "expected comparison for conditional uint256 update"
      if facts.contains opposite then
        enabled := false
        break
      return .split g opposite
    if enabled then active := change :: active
  return .leaf active.reverse

/-- A binary tree with at most 128 leaves has at most 255 nodes. Count
    internal and skipped nodes as well as the emitted checks, so even a
    constructor where every leaf is a literal copy has bounded expansion. -/
private def paths (writes : Writes) (name : String) (creation : Bool) :
    Nat → List (List Expr) → List Rule → Parsing (List Rule)
  | _, [], acc => pure acc.reverse
  | 0, _, _ => throw "too many independent conditional uint256 paths"
  | fuel+1, facts :: pending, acc => do
    match ← classify writes facts with
    | .split yes no =>
      paths writes name creation fuel ((no :: facts) :: (yes :: facts) :: pending) acc
    | .leaf changes =>
      let r ← check changes name facts.reverse creation
      paths writes name creation fuel pending (r.toList ++ acc)

private def checks (rules : List Rule) (name : String) (guards : List Expr)
    (creation : Bool) : Parsing (List Rule) := do
  let writes : Writes := rules.filterMap fun r => do
    let .write (.scalar key) change := r.clause | none
    if key == name then some (r.guards,change) else none
  -- Preserve the exact existing AST and work budget on a single guard.
  if writes.all (·.1 == guards) then
    return (← check (writes.map Prod.snd) name guards creation).toList
  paths writes name creation 255 [[]] []

/-- Leave all writes in source order, including the static effect barrier.
    Directly after the last syntactic write to a slot, at most one generated
    check runs. Paths with no active write need no check at all. -/
def checked (names : List String) (rules : List Rule) (creation := false) : Parsing (List Rule) := do
  if names.isEmpty then return rules
  let mut pending := names
  let mut result := []
  for r in rules.reverse do
    if let .write (.scalar key) _ := r.clause then
      if pending.contains key then
        result := (← checks rules key r.guards creation) ++ result
        pending := pending.erase key
    result := r :: result
    unless result.length ≤ 128 do throw "checked transition exceeds 128 clauses"
  return result

def methods (names : List String) (ms : List (Method × Bool)) : Parsing (List (Method × Bool)) := do
  if names.isEmpty then return ms
  ms.mapM fun (m,word) => do
    return ({m with body := ← checked names m.body}, word)

end FormalEVM.DSL.Source.Storage
