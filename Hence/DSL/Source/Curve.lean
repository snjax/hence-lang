import Hence.DSL.Source.Expressions

namespace Hence.DSL.Source

/- A level L satisfies a*L*w + L^k = b*sum*w, with w a positive
   multiple of the product of the reserves. The compiler compares
   the two sides directly. No subtraction or division of curve values. -/
namespace Curve

def product (c : Curve) (xs : List Expr) := xs.foldl Expr.mul (.lit c.multiplier)
def sum (xs : List Expr) := xs.drop 1 |>.foldl Expr.add (xs.headD (.lit 0))
def power (c : Curve) (d : Expr) := (List.range (c.degree-1)).foldl (fun t _ => Expr.mul t d) d

def sides (c : Curve) (xs : List Expr) (d : Expr) : Expr × Expr :=
  let w := c.product xs
  (.add (.mul (.mul (.lit c.slope) d) w) (c.power d), .mul (.mul (.lit c.rate) (sum xs)) w)

/-- Match the complete equation, including the product and every occurrence
    of its parameters. A different polynomial needs its own solver. -/
def declare (types : Catalog) (env : Bindings) (name : String) (ts : Tokens) :
    Parsing (Catalog × Tokens) := do
  fresh types env name
  let param : Tokens → Except String (String × Tokens)
    | x :: ":" :: "UInt" :: more => .ok (x,more)
    | _ => .error "expected a UInt reserve"
  let (ps,"=" :: d :: "{" :: "let" :: w :: "=" :: more) ← arguments param ts
    | throw "expected curve name(reserves) = level { let weight = ... equation }"
  unless 2 ≤ ps.length do throw "expected at least two reserves"
  let mut localEnv : Bindings := []
  for x in (ps ++ [d]).zipIdx do
    fresh types ((name,⟨.nat,.lit 0,false⟩) :: localEnv ++ env) x.1
    localEnv := (x.1,⟨.nat,.arg x.2,false⟩) :: localEnv
  fresh types ((name,⟨.nat,.lit 0,false⟩) :: localEnv ++ env) w
  let (weight,ts) ← valueP types localEnv more
  let (.eq left right,"}" :: rest) ← conditionP {types with curveEquation := true} ((w,weight) :: localEnv) ts
    | throw "expected a closed curve equation with =="
  let .add (.mul (.mul (.lit a) _) _) pow := left | throw "expected a*level*weight + level^k"
  let .mul (.mul (.lit b) _) _ := right | throw "expected b*sum*weight"
  let .lit m := (List.range ps.length).foldl (fun e _ => match e with
    | .mul l _ => l
    | _ => e) weight.expr | throw "expected a scaled product of reserves"
  let degree := match pow with
    | .mul (.mul (.mul ..) _) _ => 4
    | .mul (.mul ..) _ => 3
    | _ => 2
  let c : Curve := ⟨ps.length,a,b,m,degree⟩
  let xs := (List.range ps.length).map Expr.arg
  unless 0 < m && 0 < a && a < b && b ≤ 2*a &&
      weight.expr == c.product xs && (left,right) == c.sides xs (.arg ps.length) do
    throw "unsupported curve equation or coefficients"
  return ({types with curves := (name,c) :: types.curves},rest)

def declarations (types : Catalog) (env : Bindings) : Nat → Tokens → Parsing (Catalog × Tokens)
  | 0,_ => throw "too many curves"
  | fuel+1,"curve" :: name :: ts => do
    let (next,rest) ← declare types env name ts
    declarations next env fuel rest
  | _,ts => pure (types,ts)

def call (types : Catalog) (env : Bindings) (ts : Tokens) : Parsing (Curve × List Expr × Tokens) := do
  let name :: more := ts | throw "expected a curve call"
  let some c := types.curves.lookup name | throw ("unknown curve " ++ name)
  let (values,rest) ← argumentsM (valueP types env) more
  unless values.length == c.arity do throw "wrong curve arity"
  return (c,← values.mapM (·.nat),rest)

def test (c : Curve) (xs : List Expr) (level : Expr) (above : Bool) : Parsing Expr := do
  let (left,right) := c.sides xs level
  let p := if above then Expr.le left right else Expr.le right left
  Work.expression p
  return p

def invariantP (types : Catalog) (env : Bindings) (ts : Tokens) : Parsing (Invariant × Tokens) := do
  let (c,xs,">=" :: more) ← call types env ts | throw "expected curve(reserves) >= level"
  let (level,rest) ← valueP types env more
  return (.holds (← c.test xs (← level.nat) true),rest)

end Curve
end Hence.DSL.Source
