import FormalEVM.DSL.Source.Expressions

namespace FormalEVM.DSL.Source.Round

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

end FormalEVM.DSL.Source.Round
