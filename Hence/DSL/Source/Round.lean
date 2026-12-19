import Hence.DSL.Source.Expressions

namespace Hence.DSL.Source.Round

/-- A local interval is a *value*, so it needs a unique solution. Leave
    general nondeterministic choices to storage postconditions. The marker
    is internal to recognition, never to substitution or ABI encoding. -/
private def marker : Expr := .scalar "$round"

private def independent : Expr → Bool
  | .scalar k => k != "$round"
  | .lit _ | .arg _ | .response _ => true
  | .add x y | .sub x y | .mul x y | .div x y => independent x && independent y
  | _ => false

private def factor : Expr → Option Expr
  | .mul x y =>
    if x == marker && independent y then some y
    else if y == marker && independent x then some x
    else none
  | _ => none

private def sum (x y : Expr) (e : Expr) : Bool := e == .add x y || e == .add y x
private def product (x y : Expr) (e : Expr) : Bool := e == .mul x y || e == .mul y x

/-- For positive d both bands have one Nat solution. Retain *both*
    comparisons as guards on the candidate in the resulting contract.
    A zero divisor has no witness and fails the ordinary partial let. -/
private def witness (lo hi : Expr) : Option Expr := do
  let .le a b := lo | none
  let .lt c e := hi | none
  if let some d := factor b then
    if independent a && factor c == some d && sum a d e then
      return .div (.sub (.add a d) (.lit 1)) d
  if let some d := factor a then
    if independent b && c == b && (product d (.add marker (.lit 1)) e || sum a d e) then
      return .div b d
  none

private def bounds (types : Catalog) (env : Bindings) (ts : Tokens) :
    Parsing (Expr × Expr × Tokens) := do
  let (a,"&&" :: more) ← conditionP types env ts | throw "expected two bounds on local unknown"
  let (b,"}" :: rest) ← conditionP types env more | throw "expected exactly two bounds on local unknown"
  return (a,b,rest)

def localP (types : Catalog) (env : Bindings) (x : String) (ts : Tokens) :
    Parsing (List Rule × Bindings × Tokens) := do
  fresh types env x
  let bind := fun v => (x,Value.mk .nat v false) :: env
  let (a,b,_) ← bounds types (bind marker) ts
  let some q := witness a b <|> witness b a |
    throw ("expected a unique floor or ceiling for " ++ x ++
      " (d*q <= n && n < d*(q+1) or n <= d*q && d*q < n+d)")
  Work.expression q
  -- Reparse with a lexical binding to keep the exact tests and their
  -- order, including formula expansion and captures of previous lets.
  let inner := bind q
  let (left,right,rest) ← bounds types inner ts
  return ([⟨[],.check q⟩,⟨[],.require left none⟩,⟨[],.require right none⟩],inner,rest)

end Hence.DSL.Source.Round

namespace Hence.DSL.Source

/-- Exact, one-sided rounding of a nondecreasing ratio (factor * output) / scale.
    This is a transition constraint. No previous value is persisted. -/
structure Ratio where
  factor : Expr
  output : String
  scale : Expr

namespace Ratio

def parse (types : Catalog) (env : Bindings) (ts : Tokens) : Parsing (Ratio × Tokens) := do
  let (num,"," :: ts) ← valueP types env ts | throw "expected ratio(numerator, denominator)"
  let (den,")" :: "error" :: "(" :: y :: ")" :: "<" :: "1" :: rest) ← valueP types env ts
    | throw "expected error(field) < 1"
  let .mul a b ← num.nat | throw "expected a product with the rounded field"
  let factor ← if b == .scalar y then pure a else if a == .scalar y then pure b
    else throw "the rounded field must be a factor of the numerator"
  return (⟨factor,y,← den.nat⟩,rest)

/-- All factors must be positive in both states, justified by the ordinary
    state invariants. A second occurrence of the unknown would be nonlinear. -/
private def validate (invs : List Invariant) (y : String) : Expr → Parsing Unit
  | .mul a b => do validate invs y a; validate invs y b
  | .lit (_+1) => pure ()
  | .scalar k => do
    if k == y then throw "the rounded field must occur only once"
    unless invs.contains (.holds (.lt (.lit 0) (.scalar k))) do
      throw ("ratio requires invariant 0 < " ++ k)
  | _ => throw "expected a product of positive state fields or constants"

private def after (writes : List (String × Expr)) : Expr → Expr
  | .scalar k => (writes.lookup k).getD (.scalar k)
  | .mul a b => .mul (after writes a) (after writes b)
  | e => e

private def product (a : Expr) : Expr → Expr
  | .mul b c => product (product a b) c
  | b => .mul a b

/-- For a positive unit U and target T the two inequalities specify the
    unique natural Y with 0 ≤ Y - T/U < 1 over the rationals. A declared
    upper bound B admits a solution exactly when T ≤ B*U. -/
private def lower (r : Ratio) (bound : Option Nat) (m : Method) : Parsing Method := do
  let y := Expr.scalar r.output
  let mut writes := []
  let mut solve := false
  for rule in m.body do
    match rule.clause with
    | .call .. => throw "ratio invariants require local methods"
    | .write (.scalar k) change =>
      unless rule.guards.isEmpty && (writes.lookup k).isNone do
        throw "ratio invariants require one unconditional write per updated field"
      if k == r.output then
        unless change == .unknown && !solve do throw ("expected " ++ k ++ " = ?")
        solve := true
      else
        let rhs ← match change with
          | .assign e => pure e
          | .credit e => pure (Expr.add (.scalar k) e)
          | .debit e => pure (Expr.sub (.scalar k) e)
          | _ => throw "unexpected second unknown in ratio method"
        writes := (k,rhs) :: writes
    | .write .. => throw "ratio invariants require scalar state"
    | _ => pure ()
  let factor := after writes r.factor
  let scale := after writes r.scale
  if !solve then
    if factor == r.factor && scale == r.scale then return m
    throw (m.name ++ " must specify " ++ r.output ++ " = ? for the ratio invariant")
  let target := product (.mul r.factor y) scale
  let unit := product factor r.scale
  let mut guards := []
  if let some cap := bound then
    let fits := Expr.le target (.mul (.lit cap) unit)
    Work.expression fits
    guards := [Rule.mk [] (.require fits none)]
  let value := Expr.mul (.arg 0) (.arg 1)
  let constraints ← [Expr.le (.arg 2) value, .lt value (.add (.arg 2) (.arg 1))].mapM fun p => do
    for e in [unit,target,p] do Work.expression e
    return Rule.mk [] (.write y (.constrain [unit,target] p))
  let (pre,body) := m.body.span fun rule => match rule.clause with
    | .require .. | .check .. => true
    | _ => false
  let body := pre ++ guards ++ body ++ constraints
  unless body.length ≤ 128 do throw "ratio transition exceeds 128 clauses"
  return {m with body}

def methods (r : Ratio) (invs : List Invariant) (ms : List (Method × Bool)) :
    Parsing (List (Method × Bool)) := do
  validate invs r.output r.factor
  validate invs r.output r.scale
  let caps := invs.filterMap fun inv => do
    let .holds (.le (.scalar k) (.lit n)) := inv | none
    if k == r.output then some n else none
  ms.mapM fun (m,word) => do return (← r.lower caps.min? m,word)

end Ratio
end Hence.DSL.Source
