import Hence.DSL.Source.Factory
import Lean.Compiler.CSimpAttr
import Lean.Meta.Basic

open Hence.DSL

private def bytes (s : String) : List Nat := s.toUTF8.data.toList.map UInt8.toNat

private def readOk {α : Type} (p : Except String α) : IO α :=
  match p with
  | .ok v => pure v
  | .error msg => throw (IO.userError msg)

private def reject (src : String) : IO Unit := do
  if (Source.parse (bytes ("contract Bad { " ++ src ++ " }"))).toOption.isSome then
    throw (IO.userError ("accepted invalid definition or call " ++ src))

private def same (x y : String) : IO Unit := do
  let parse := fun body => readOk (Source.parse (bytes ("contract C { " ++ body ++ " }")))
  let actual ← parse x
  let expected ← parse y
  unless actual == expected do throw (IO.userError ("wrong expansion " ++ x))

private def exhausted {α : Type} (result : Except String α) : IO Unit :=
  match result with
  | .error "expanded contract exceeds 131072 work units" => pure ()
  | .error msg => throw (IO.userError ("unexpected parser failure " ++ msg))
  | .ok _ => throw (IO.userError "accepted excessive total expansion")

-- Fail promptly if the early-exit replacement is lost. Evaluating the
-- entire tree used by the executable test below would stall the suite.
open Lean in
run_meta do
  unless (← Compiler.CSimp.replaceConstant? (← getEnv) (mkConst ``Source.Work.budget)).isSome do
    throwError "executable work budget must stop at exhaustion"

-- A DAG with 17 unique nodes represents 131071 occurrences. The shared
-- subtrees may be evaluated once, but their cost still adds up twice.
private def repeated : Nat → Expr
  | 0 => .arg 0
  | n+1 => let x := repeated n; .add x x

private def full : Expr := .field "x" (repeated 16)

example : Source.Work.budget Source.Work.limit full = some 0 := by decide +kernel
example : Source.Work.budget Source.Work.limit (.field "x" full) = none := by decide +kernel

private def limits : IO Unit := do
  unless Source.Work.budget Source.Work.limit full == some 0 do
    throw (IO.userError "rejected an expansion exactly at the work limit")
  -- The executable parser must stop after 131072 occurrences even when
  -- evaluating the complete expansion would take more than 2^48 visits.
  exhausted (Source.runParser (Source.Work.expression (repeated 48)))
  -- The repeated expression at each individual call has only 1023 nodes.
  -- Every declaration and every use counts, including in another method.
  let formulas := "formula d0(x: Nat) = x " ++ String.join ((List.range 9).map fun k =>
    s!"formula d{k+1}(x: Nat) = d{k}(x) + d{k}(x) ")
  let views := String.join ((List.range 128).map fun k => s!"external pure v{k}(x: Nat) = d9(x) ")
  let src := "contract Many { " ++ formulas
  let _ ← readOk (Source.parse (bytes (src ++ "external pure v(x: Nat) = d9(x) }")))
  exhausted (Source.parse (bytes (src ++ views ++ "}")))
  exhausted (Source.Factory.parse (bytes (src ++ "constructor(x: Nat) { } " ++ views ++ "}")))
  -- Repeated inlining can take substantial work even with no resulting rules.
  let chain := "transition t0() { } " ++ String.join ((List.range 31).map fun k =>
    s!"transition t{k+1}() " ++ "{ " ++ s!"t{k}() t{k}() " ++ "} ")
  exhausted (Source.parse (bytes ("contract C { " ++ chain ++ "external f() = t31() }")))
  let lets := String.join ((List.range 30).map fun k => s!"let a{k+1} = a{k} + a{k} ")
  exhausted (Source.parse (bytes ("contract C { external f(a0: Nat) { " ++ lets ++ "return a30 } }")))

private def extrema : IO Unit := do
  let entry := "state due: Nat const WAD = 100 external quote(q: Nat, r: Nat) "
  let rule := "invariant due * WAD >= q * r due = min ?"
  let domain := "where fits(uint112, q, r) && r > 0 "
  let p ← readOk (Source.parse (bytes ("contract C { " ++ entry ++ domain ++ "{ " ++ rule ++ " } }")))
  let some m := p.contract.method "quote" | throw (IO.userError "missing quote")
  for (q,r) in [(79,103),(80,105),(0,77),(0,0),(1,1),(1,2^112),(2^112,1)] do
    let some plan := m.execute {args := [q,r]} | throw (IO.userError "no quote plan")
    if r == 0 || r ≥ 2^112 || q ≥ 2^112 then
      unless plan.result == .failure .empty do throw (IO.userError "accepted invalid input")
    else
      let eq := equation (.scalar "due") plan.updates
      unless plan.result == .success 0 && eq.bases == [none] && eq.constraints.length == 2 do
        throw (IO.userError "missing minimum bounds")
      for y in [:91] do
        let ok := eq.constraints.all fun (args,test) => test.eval {args := y :: args} == some 1
        unless ok == (y == (q*r+99)/100) do throw (IO.userError s!"wrong minimum for {q} {r} {y}")
  same (entry ++ domain ++ "{ " ++ rule ++ " }")
    (entry ++ "{ require fits(uint112, q, r) && r > 0 invariant q * r <= WAD * due due = min ? }")
  same (entry ++ "{ invariant due * WAD <= q * r due = max ? }")
    (entry ++ "{ invariant q * r >= WAD * due due=max? }")
  for (op,choice) in [(">=","min"),("<=","max")] do
    let priced ← readOk (Source.parse (bytes ("contract C { " ++ entry ++
      "{ invariant due * r " ++ op ++ " q due = " ++ choice ++ " ? } }")))
    let some price := priced.contract.method "quote" | throw (IO.userError "missing priced quote")
    for (q,r) in [(0,0),(1,0),(0,3),(9,3),(10,3),(2,100),(10,1)] do
      let some plan := price.execute {args := [q,r]} | throw (IO.userError "no priced plan")
      if r == 0 then
        unless plan.result == .failure .empty do throw (IO.userError "accepted zero scale")
      else
        let eq := equation (.scalar "due") plan.updates
        unless plan.result == .success 0 && eq.bases == [none] && eq.constraints.length == 2 do
          throw (IO.userError "missing variable bounds")
        let expected := if choice == "min" then (q+r-1)/r else q/r
        for y in [:12] do
          let ok := eq.constraints.all fun (args,test) => test.eval {args := y :: args} == some 1
          unless ok == (y == expected) do throw (IO.userError s!"wrong {choice} for {q} {r} {y}")
  -- The two operators are contextual. Ordinary names remain valid.
  same (entry ++ "{ let max = q let min = r due = max + min }")
    (entry ++ "{ let a = q let b = r due = a + b }")
  for bad in ["invariant due * WAD >= q minimize due", "invariant due * WAD <= q maximize due",
      "due = max ?", "invariant due * WAD >= q due = max ?", "invariant due * WAD <= q due = max",
      "invariant due * WAD <= q due = ?", "invariant due * WAD <= q due = mid ?",
      "invariant due * WAD <= due + q due = max ?", "invariant due * 0 <= q due = max ?",
      "invariant due * WAD <= q r = max ?", "invariant due * WAD >= q", "due = min ?", "invariant due * WAD <= q due = min ?",
      "invariant due * WAD >= due + q due = min ?", "invariant due * 0 >= q due = min ?",
      "invariant q * WAD >= r q = min ?", "invariant due * (r + 1) >= q due = min ?",
      "invariant due * WAD >= q r = min ?", "invariant due * WAD >= q missing = min ?"] do
    reject (entry ++ "{ " ++ bad ++ " }")

private def localPrices : IO Unit := do
  let pair := "curve pool(x: UInt, y: UInt) = k {
    let w = 4*x*y
    9*k*w + k^3 == 10*(x+y)*w
  } "
  let head := "external quote(a: UInt, b: UInt, n: UInt) { "
  let pricing := "let level = min ? { level >= pool(a,b) }
    let payout = max ? { payout > 0 && pool(a+n,b-payout) >= level }
    return payout }"
  same (pair ++ head ++ pricing) (head ++ "
    let w = 4*a*b
    let d = boundary t <= 2*(a+b) { 10*(a+b)*w <= 9*t*w+t*t*t }
    let u = a+n
    let v = boundary t <= d*d*d { 9*d*(4*u*t) + d*d*d <= 10*(u+t)*(4*u*t) }
    require v < b
    return b-v }")
  -- Search the finite payout domain directly, independent of the generated solver.
  let p ← readOk (Source.parse (bytes ("contract C { " ++ pair ++ head ++ pricing ++ " }")))
  let some m := p.contract.method "quote" | throw (IO.userError "missing pair quote")
  for a in [1:7] do
    for b in [1:7] do
      for n in [:7] do
        let some plan := m.execute {args := [a,b,n]} | throw (IO.userError "no pair quote plan")
        let some d := (List.range (2*(a+b)+1)).find? (fun t =>
          10*(a+b)*(4*a*b) ≤ 9*t*(4*a*b)+t^3) | throw (IO.userError "no level")
        let choices := ((List.range b).map (·+1)).filter fun q =>
          let w := 4*(a+n)*(b-q)
          9*d*w+d^3 ≤ 10*(a+n+(b-q))*w
        let ok : Bool := match choices.getLast? with
          | some q => plan.result == .success q
          | none => plan.result == .failure .empty
        unless ok do throw (IO.userError s!"wrong optimal payout {a} {b} {n}")
  let locals := "let f = max ? { f*3 <= a }
    let pay = max ? { f + b*pay <= a }
    let due = min ? { due*n >= pay } return due }"
  same (head ++ locals) (head ++ "let f = a/3 let pay = (a-f)/b let due = (pay+n-1)/n return due }")
  same (head ++ "let q = max ? { q*a+b*q <= n } return q }")
    (head ++ "let q = n/(a+b) return q }")
  same (head ++ "let q = min ? { q*a+b*q >= n } return q }")
    (head ++ "let q = (n+(a+b)-1)/(a+b) return q }")
  same (head ++ "let q = max ? { q+q <= n } return q }")
    (head ++ "let q = n/(1+1) return q }")
  for bound in ["max ? { q*a+q*(n/b) <= n }", "min ? { a*q+(n/b)*q >= n }",
                "min ? { q*a+q*b >= n }", "max ? { q*a+q*b <= n }"] do
    let src := "contract C { " ++ head ++ "let q = " ++ bound ++ " return 7 } }"
    let contract ← readOk (Source.parse (bytes src))
    let some quote := contract.contract.method "quote" | throw (IO.userError "missing split quote")
    let args := if bound.contains "n/b" then [1,0,0] else [0,0,0]
    let some plan := quote.execute {args} | throw (IO.userError "missing split plan")
    unless plan.result == .failure .empty do throw (IO.userError ("discarded partial price " ++ bound))
  -- Even discarded choices must have a defined optimum.
  for bound in ["max ? { q*b <= a }", "min ? { q*b >= a }", "max ? { q+n <= a }"] do
    let src := "contract C { " ++ head ++ "let q = " ++ bound ++ " return 7 } }"
    let contract ← readOk (Source.parse (bytes src))
    let some quote := contract.contract.method "quote" | throw (IO.userError "missing local quote")
    for (args,ok) in [([0,0,1],false),([0,1,0],true),([7,3,1],true)] do
      let some plan := quote.execute {args} | throw (IO.userError "missing local plan")
      unless plan.result == (if ok then .success 7 else .failure .empty) do
        throw (IO.userError ("unchecked local optimum " ++ bound))
  let tr := "transition sum(k: UInt, n: UInt) { return k+n } "
  same (tr ++ "external run(n) = sum(3)") (tr ++ "external run(n: UInt) { let tmp = sum(3,n) return tmp }")
  for bad in ["external run(k) = sum(3)", "external run(n) = sum(n)",
      "external run(n) = sum(3,4)", "external run(n,k) = sum()"] do reject (tr ++ bad)
  for bad in ["q*a + q*b <= q", "q*q + q*a <= b", "q*b+q/(n+1) <= a",
      "a <= q", "q*q <= b", "q*b <= q", "a <= b", "q/b <= n"] do
    reject (head ++ "let q = max ? { " ++ bad ++ " } return q }")
  for (a,b) in [("4*x*y","4*x*x"), ("9*k*w","4*k*w"), ("10*","9*"),
      ("4*x*y","0*x*y"), ("k^3","k^5"), ("pool(a,b)","pool(a)"),
      ("pool(a,b)","pool(true,b)"), ("b-payout","b-payout*2")] do
    reject ((pair ++ head ++ pricing).replace a b)

private def ratios : IO Unit := do
  let fields := "state assets, rate, shares, fee: Nat invariant 0 < assets
    invariant 0 < shares invariant rate <= 80 invariant rate <= 60 "
  let rule := "invariant nondecreasing ratio(rate * assets, shares) error(rate) < 1 "
  let actions := "
    transition expand(n: Nat) { rate = ? shares += n }
    external issue(n: Nat) = expand(n)
    external adjust(n: Nat) { assets = n rate = ? }
    external collect() { fee += 1 }
    external view read() = rate"
  let natural := "invariant nondecreasing(rate * assets / shares) "
  let positive := fields ++ "invariant 0 < rate "
  same (positive ++ natural ++ actions.replace "rate = ?" "rate = min ?")
    (positive ++ rule ++ actions)
  same (positive ++ "invariant nondecreasing(rate * assets / shares^2) " ++ actions)
    (positive ++ rule.replace ", shares)" ", shares * shares)" ++ actions)
  reject (positive ++ natural ++ actions.replace "rate = ?" "rate = max ?")
  reject (positive ++ natural ++ actions.replace "rate = ?" "minimize rate")
  reject (fields ++ natural ++ actions)
  for bad in ["rate * assets / rate", "rate * assets / shares^3", "rate * assets / 0",
      "assets * shares / 1", "assets * rate / shares / shares"] do
    reject (positive ++ "invariant nondecreasing(" ++ bad ++ ") " ++ actions)
  let source := "contract C { " ++ fields ++ rule
  let p ← readOk (Source.parse (bytes (source ++ actions ++ " }")))
  let factory ← readOk (Source.Factory.parse (bytes (source ++
    " constructor(start: Nat) { assets = start shares = 2 rate = 7 } " ++ actions ++ " }")))
  unless p == factory.program do throw (IO.userError "missing factory ratio constraint")
  let entry : State := fun k => match k with
    | .scalar "assets" => 3
    | .scalar "shares" => 2
    | .scalar "rate" => 7
    | _ => 0
  -- 21/2 at entry. Vary one side of the fraction at a time and check
  -- the actual generated predicates for every candidate, including ties.
  for (method,arg,target,unit) in [("issue",1,63,6),("issue",2,84,6),("adjust",7,42,14)] do
    let some m := p.contract.method method | throw (IO.userError "missing method")
    let some plan := m.execute {args := [arg], read := entry} | throw (IO.userError "no plan")
    let eq := equation (.scalar "rate") plan.updates
    unless plan.result == .success 0 && eq.bases == [none] && eq.constraints.length == 2 do
      throw (IO.userError "missing ratio bounds")
    for y in [:62] do
      let ok := eq.constraints.all fun (args,test) => test.eval {args := y :: args} == some 1
      unless ok == (decide (target ≤ y * unit) && decide (y * unit < target + unit)) do
        throw (IO.userError s!"incorrect ratio on {method} for {y}")
  let some m := p.contract.method "issue" | throw (IO.userError "missing issue")
  let some plan := m.execute {args := [16], read := entry} | throw (IO.userError "no plan")
  unless plan.result == .failure .empty do throw (IO.userError "ignored tighter output cap")
  for bad in ["shares += 1", "rate = 1", "assets += 1 assets += 1 rate = ?",
      "if fee < 2 { shares += 1 } rate = ?", "rate = ? rate = ?", "shares = ? rate = ?"] do
    reject (fields ++ rule ++ actions ++ " external bypass() { " ++ bad ++ " }")
  for bad in ["ratio(rate * assets, rate)", "ratio(rate * rate, shares)",
      "ratio(rate * assets, 0)", "ratio(rate * fee, shares)", "ratio(assets * shares, 1)"] do
    reject (fields ++ "invariant nondecreasing " ++ bad ++ " error(rate) < 1 " ++ actions)
  reject (fields ++ rule ++ rule ++ actions)
  reject (fields ++ rule.replace "< 1" "<= 1" ++ actions)

/-- Enumerate feasible quantities directly. A positive total scale bounds
    the optimum by the target even for the rounded-up minimum. -/
private def combinedPrices : IO Unit := do
  let examples := [("max ? { q*a+b*q <= n }", false, false),
    ("min ? { q*a+b*q >= n }", true, false),
    ("max ? { 3 + (q*a+b*q)*2 <= n }", false, true)]
  for (choice, least, charges) in examples do
    let text := "contract Split { external quote(a: UInt, b: UInt, n: UInt) { let q = " ++ choice ++ " return q } }"
    let .ok d := Source.parse (bytes text) | throw (IO.userError choice)
    let some method := d.contract.method "quote" | throw (IO.userError "missing method")
    for a in [:9] do
      for b in [:9] do
        for n in [:40] do
          let some plan := method.execute {args := [a,b,n]} | throw (IO.userError "missing local plan")
          let candidates := (List.range (n+1)).filter fun q =>
            let bill := if charges then 3 + (q*a+b*q)*2 else q*a+b*q
            (a+b > 0) && (if least then decide (bill ≥ n) else decide (bill ≤ n))
          let expected := if least then candidates.head? else candidates.getLast?
          let ok : Bool := match expected with
            | some q => plan.result == .success q
            | none => plan.result == .failure .empty
          unless ok do throw (IO.userError s!"wrong payout {choice} {a} {b} {n}")

def main : IO Unit := do
  combinedPrices
  extrema
  localPrices
  ratios
  limits
  -- Direct transition calls keep argument checks even for discarded results.
  same "
    state amount: Nat
    formula ratio(x: Nat) = 30 / x
    transition change(ignored: Nat) { amount = 2 }
    external set(d: Nat) = change(ratio(d))"
    "
    state amount: Nat
    external set(d: Nat) { let ignored = 30 / d amount = 2 }"
  same "
    state amount: Nat
    formula ratio(x: Nat) = 30 / x
    transition change(n: Nat) { amount = n }
    external set(d: Nat) { change(ratio(d + 1)) }"
    "
    state amount: Nat
    external set(d: Nat) { let next = 30 / (d + 1) amount = next }"
  same "
    state amount: Nat
    transition change(n: Nat) { amount = n }
    external set(d: Nat) = change(d)"
    "
    state amount: Nat
    external set(d: Nat) { amount = d }"

  -- Names x and y are intentionally reversed at the call site.
  same "
    state stock: Nat
    const factor = 3
    formula mix(x: Nat, y: Nat) = x * factor + y
    formula scaled(y: Nat, x: Nat) = mix(y + 1, x)
    formula limit() = mix(stock, 4)
    invariant limit() <= 1000
    external view price(x: Nat, y: Nat) = 2 * scaled(y, x + stock)"
    "
    state stock: Nat
    invariant stock * 3 + 4 <= 1000
    external view price(x: Nat, y: Nat) = 2 * ((y + 1) * 3 + (x + stock))"
  same "
    state left: Nat
    formula weight(x: Nat) = x * 2
    event Debited(Nat)
    error Insufficient(Nat)
    external take(x: Nat) {
      let debit = weight(x)
      if x <= 100 {
        require debit <= left else Insufficient(weight(x))
        left -= debit
        emit Debited(weight(x))
      }
    }"
    "
    state left: Nat
    event Debited(Nat)
    error Insufficient(Nat)
    external take(x: Nat) {
      let debit = x * 2
      if x <= 100 {
        require debit <= left else Insufficient(x * 2)
        left -= debit
        emit Debited(x * 2)
      }
    }"
  same "
    formula frac(n: Nat, d: Nat) = n / d
    const start = frac(10, 2)
    state available: Nat
    constructor() { available = start }
    external view split(x: Nat) = frac(available, x)"
    "
    state available: Nat
    constructor() { available = 5 }
    external view split(x: Nat) = available / x"
  let source := "contract C { state left: Nat formula next(x: Nat) = x + left
    constructor(n: Nat) { left = n } external view get(y: Nat) = next(y) }"
  let factory ← readOk (Source.Factory.parse (bytes source))
  let plain ← readOk (Source.parse (bytes
    "contract C { state left: Nat external view get(y: Nat) = y + left }"))
  unless factory.program == plain do throw (IO.userError "constructor arguments escaped into a formula")
  for bad in [
    "const p = 2^256 const q = p*p*p*p*p*p*p*p*p*p const r = q*q*q*q*q*q*q*q",
    "state a: Nat transition put(y: storage Nat) { y = 1 } external f() = put(a + 1)",
    "state a: Nat formula id(x: Nat) = x transition put(y: storage Nat) { y = 1 } external f() = put(id(a))",
    "formula use(a: Nat) = a external view p() = use()",
    "formula use(a: Nat) = a external view p() = use(1,2)",
    "formula use(a: Nat) = a external view p() = use(true)",
    "formula use(a: Nat) = a external view p(x: address) = use(x)",
    "formula use(a: Nat) = a external view p() = use(1,)",
    "formula use(a: address) = 2",
    "formula use(a: storage Nat) = a",
    "formula use(a: Nat, a: Nat) = a",
    "formula use(a: Nat, b: Nat) = a external view p() = use(2, 1 / 0)",
    "formula use() = true",
    "formula use(x: Nat) = use(x)",
    "formula use(x: Nat) = later(x) formula later(x: Nat) = x",
    "formula use(x: Nat) = x + y external view p(y: Nat) = use(y)",
    "formula use(x: Nat) = x formula use(y: Nat) = y",
    "state total: Nat formula total() = 1",
    "formula fn() = 1 external view fn() = 2",
    "state x: Nat formula readX() = x external pure value() = readX()",
    "state x: Nat formula id(y: Nat) = y external f() { id(x) = 1 }",
    "formula id(y: Nat) = y state x: Nat external f() { let z = id(x) z = 2 }",
    "formula q(x: Nat) = 1 / x const bad = q(0)",
    "formula twice(x: Nat) = x + x external pure big(x: Nat) = " ++
      (List.replicate 16 "twice(").foldr (· ++ ·) "x" ++ String.ofList (List.replicate 16 ')')
  ] do reject bad
  IO.println "Formula AST, scope, ABI, constructor, type and expansion controls passed"
