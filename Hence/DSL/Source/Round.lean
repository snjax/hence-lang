import Hence.DSL.Source.Curve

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

/-- Check independence even through fields and previously solved roots.
    The private marker is outside the source identifier alphabet. -/
private def fixed : Expr → Bool
  | .scalar x => x != "$round"
  | .field _ a => fixed a
  | .relation _ a b | .boundary _ a b | .add a b | .sub a b | .mul a b | .div a b
  | .le a b | .lt a b | .eq a b | .ne a b => fixed a && fixed b
  | _ => true

/-- Sum prices for a single local result. Preserve every coefficient as a
    strict operand, even when an earlier term is zero. Only homogeneous
    sums are admissible here. Fixed charges are inverted by budget. -/
private def price : Expr → Option Expr
  | .add a b => return .add (← price a) (← price b)
  | .mul a b =>
    if a == marker && fixed b then some b
    else if b == marker && fixed a then some a
    else none
  | e => if e == marker then some (.lit 1) else none

/-- Invert positive factors from the outside in. A zero factor leaves no
    greatest solution and a negative remainder leaves no feasible solution.
    Both fail the partial arithmetic check, even for unused bindings. -/
private def budget (target : Expr) : Expr → Except String Expr
  | .mul a b => do
    if fixed b then budget (.div target b) a
    else if fixed a then budget (.div target a) b
    else throw "nonlinear payout"
  | .add a b => do
    if fixed b then budget (.sub target b) a
    else if fixed a then budget (.sub target a) b
    else
      let some d := price (.add a b) | throw "expected a sum of scaled payouts"
      return .div target d
  | e => do
    unless e == marker do throw "missing payout in the upper bound"
    return target

/-- Emit the same partial value checks as explicit lets. They also keep
    the arguments defined when no later rule reads the result. -/
private def solution (x : String) (env : Bindings) (checks : List Expr) (q : Expr)
    (rest : Tokens) : Parsing (List Rule × Bindings × Tokens) := do
  let rules ← (checks ++ [q]).mapM fun e => do
    Work.expression e
    pure (Rule.mk [] (.check e))
  return (rules,(x,⟨.nat,q,false⟩) :: env,rest)

/-- The local level is the least integer on or above the implicit root.
    At twice the sum, 2*a >= b suffices for the upper bracket. -/
private def level (types : Catalog) (arity : Nat) (env : Bindings) (x : String)
    (ts : Tokens) : Parsing (List Rule × Bindings × Tokens) := do
  let (c,xs,"}" :: rest) ← Curve.call types env ts | throw "expected one curve lower bound"
  let test ← c.test xs (.arg arity) false
  let d := Expr.boundary arity (.mul (.lit 2) (Curve.sum xs)) test
  solution x env [c.product xs] d rest

/-- Maximize a positive debit by solving for the least remaining reserve.
    Exactly one reserve may depend on the proposed debit, as y - debit.
    Failure to reach the level, or a minimum >= y, gives no solution. -/
private def debit (types : Catalog) (arity : Nat) (env : Bindings) (x : String)
    (ts : Tokens) : Parsing (List Rule × Bindings × Tokens) := do
  let inner := (x,Value.mk .nat marker false) :: env
  let (c,xs,">=" :: more) ← Curve.call types inner ts | throw "expected curve(reserves) >= level"
  let (d,"}" :: rest) ← valueP types env more | throw "expected one curve lower bound"
  let d ← d.nat
  let [.sub y q] := xs.filter (!fixed ·) | throw "expected exactly one reserve minus the payout"
  unless q == marker && fixed y do throw "expected reserve minus the payout"
  let args := xs.map (fun e => if fixed e then e else .arg arity)
  let test ← c.test args d true
  let v := Expr.boundary arity (c.power d) test
  let inputs := xs.filter fun e => fixed e && (match e with | .add .. => true | _ => false)
  let (rules,_,_) ← solution x env inputs v rest
  Work.expression (.lt v y)
  let result := (x,Value.mk .nat (.sub y v) false) :: env
  -- Keep positivity before the enclosing transition's return check.
  return (rules ++ [⟨[],.require (.lt v y) none⟩],result,rest)

def chooseP (types : Catalog) (arity : Nat) (env : Bindings) (x op : String)
    (ts : Tokens) : Parsing (List Rule × Bindings × Tokens) := do
  fresh types env x
  if let head :: ">=" :: fn :: "(" :: _ := ts then
    if head == x && op == "min" && (types.curves.lookup fn).isSome then
      return ← level types arity env x (ts.drop 2)
  if let head :: ">" :: "0" :: "&&" :: more := ts then
    if head == x && op == "max" then return ← debit types arity env x more
  let inner := (x,Value.mk .nat marker false) :: env
  let (.le lhs rhs,"}" :: rest) ← conditionP types inner ts
    | throw "expected one non-strict bound on the local result"
  if op == "max" && fixed rhs then
    return ← solution x env [] (← budget rhs lhs) rest
  if op == "min" && fixed lhs then
    let some d := price rhs | throw "expected a scaled local minimum"
    return ← solution x env [] (.div (.sub (.add lhs d) (.lit 1)) d) rest
  throw "bound has the wrong direction or depends on the result"

inductive Choice where
  | least
  | greatest

/-- Require feasibility and exclude the adjacent better integer. For
    positive U these bounds pick a unique result without choosing a
    division algorithm. Arguments are the result, U and T, respectively. -/
def extremum (choice : Choice) (z unit target : Expr) : Parsing (List Rule) := do
  let value := Expr.mul (.arg 0) (.arg 1)
  let tests := match choice with
    | .least => [Expr.le (.arg 2) value, .lt value (.add (.arg 2) (.arg 1))]
    | .greatest => [Expr.le value (.arg 2), .lt (.arg 2) (.add value (.arg 1))]
  tests.mapM fun p => do
    for e in [unit,target,p] do Work.expression e
    return Rule.mk [] (.write z (.constrain [unit,target] p))

/-- A method invariant binds one result. All other operands come from
    the entry frame. A zero scale reverts even for a zero target. -/
def extremumP (types : Catalog) (env : Bindings) (ts : Tokens) :
    Parsing (List Rule × Tokens) := do
  let (_, name :: "=" :: op :: "?" :: rest) ← conditionP types env ts
    | throw "expected field = min ? or field = max ? after a method invariant"
  let ⟨.nat,.scalar k,true⟩ ← resolve env name | throw "expected a writable UInt field"
  let inner := (name,Value.mk .nat marker false) :: env
  let (.le left right,_) ← conditionP types inner ts
    | throw "expected <= or >= in the method invariant"
  let (choice,scaled,target) ← match op with
    | "min" => pure (Choice.least,right,left)
    | "max" => pure (Choice.greatest,left,right)
    | _ => throw "expected min ? or max ?"
  let some unit := factor scaled
    | throw ("expected a lower bound for min or an upper bound for max on " ++ name)
  let domain : List Rule ← match unit with
    | .lit (_+1) => pure []
    | .arg _ | .scalar _ => pure [⟨[],.require (.lt (.lit 0) unit) none⟩]
    | _ => throw "expected a positive constant, input or stored scale"
  unless independent target do throw "the bound must be independent of the result"
  let z := Expr.scalar k
  return (domain ++ (⟨[],.write z .unknown⟩ :: (← extremum choice z unit target)),rest)

end Hence.DSL.Source.Round

namespace Hence.DSL.Source

/-- Compare fractions by cross multiplication. The outer slash in this
    declaration is exact. No ratio is stored or divided on chain. -/
structure Ratio where
  numerator : Expr
  scale : Expr
  /-- The original error(field) < 1 spelling fixes the unknown up front. -/
  fixed : Option String := none

namespace Ratio

def parse (types : Catalog) (env : Bindings) : Tokens → Parsing (Ratio × Tokens)
  | "(" :: ts => do
    let (v,")" :: rest) ← valueP types env ts | throw "expected a closed fraction"
    let .div num den ← v.nat | throw "expected nondecreasing(numerator / denominator)"
    return (⟨num,den,none⟩,rest)
  | "ratio" :: "(" :: ts => do
    let (num,"," :: ts) ← valueP types env ts | throw "expected ratio(numerator, denominator)"
    let (den,")" :: "error" :: "(" :: y :: ")" :: "<" :: "1" :: rest) ← valueP types env ts
      | throw "expected error(field) < 1"
    return (⟨← num.nat,← den.nat,some y⟩,rest)
  | _ => throw "expected nondecreasing(numerator / denominator)"

private def factor (r : Ratio) (y : String) : Parsing Expr := do
  let .mul a b := r.numerator | throw "expected a product with the minimized field"
  if b == .scalar y then return a
  if a == .scalar y then return b
  throw "the minimized field must be a factor of the numerator"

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

private def capFor (invs : List Invariant) (field : String) : Option Nat :=
  (invs.filterMap fun inv => do
    let .holds (.le (.scalar k) (.lit n)) := inv | none
    if k == field then some n else none).min?

/-- For a positive unit U and target T the two inequalities specify the
    unique natural Y with 0 ≤ Y - T/U < 1 over the rationals. A declared
    upper bound B admits a solution exactly when T ≤ B*U. -/
private def lower (r : Ratio) (invs : List Invariant) (m : Method) : Parsing Method := do
  let mut writes := []
  let mut output := none
  let mut ranges := []
  for rule in m.body do
    match rule.clause with
    | .call .. => throw "ratio invariants require local methods"
    | .write (.scalar k) change =>
      unless rule.guards.isEmpty && (writes.lookup k).isNone && output != some k do
        throw "ratio invariants require one unconditional write per updated field"
      if change == .unknown then
        if output.isSome || r.fixed.any (· != k) then throw "unexpected unknown in ratio method"
        output := some k
      else
        if let .credit amount := change then
          if let some cap := capFor invs k then
            let fits := Expr.le amount (.sub (.lit cap) (.scalar k))
            Work.expression fits
            ranges := Rule.mk [] (.require fits none) :: ranges
        let rhs ← match change with
          | .assign e => pure e
          | .credit e => pure (Expr.add (.scalar k) e)
          | .debit e => pure (Expr.sub (.scalar k) e)
          | _ => throw "unexpected second unknown in ratio method"
        writes := (k,rhs) :: writes
    | .write .. => throw "ratio invariants require scalar state"
    | _ => pure ()
  let scale := after writes r.scale
  let some name := output | do
    if after writes r.numerator == r.numerator && scale == r.scale then return m
    throw (m.name ++ " requires a numerator field = min ?")
  let base ← r.factor name
  validate invs name base
  validate invs name r.scale
  let y := Expr.scalar name
  let target := product (.mul base y) scale
  let unit := product (after writes base) r.scale
  let mut guards := []
  if let some cap := capFor invs name then
    let fits := Expr.le target (.mul (.lit cap) unit)
    Work.expression fits
    guards := [Rule.mk [] (.require fits none)]
  let constraints ← Round.extremum .least y unit target
  let (pre,body) := m.body.span fun rule => match rule.clause with
    | .require .. | .check .. => true
    | _ => false
  let limits := ranges.reverse.filter (!pre.contains ·)
  -- Keep explicit errors ahead of any inferred feasibility checks.
  let body := if r.fixed.isSome || pre.any (fun r => match r.clause with
      | .require _ (some _) => true
      | _ => false) then pre ++ guards ++ body ++ constraints
    else limits ++ pre ++ guards ++ body ++ constraints
  unless body.length ≤ 128 do throw "ratio transition exceeds 128 clauses"
  return {m with body}

def methods (r : Ratio) (invs : List Invariant) (ms : List (Method × Bool)) :
    Parsing (List (Method × Bool)) := do
  if let some y := r.fixed then
    validate invs y (← r.factor y)
    validate invs y r.scale
  else
    validate invs "" r.numerator
    validate invs "" r.scale
  ms.mapM fun (m,word) => do return (← r.lower invs m,word)

end Ratio
end Hence.DSL.Source
