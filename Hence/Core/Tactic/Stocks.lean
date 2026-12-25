import Hence.Core.Tactic.Compare
import Hence.Core.Tactic.Derived

/-!
The value of a share must not fall: `x*y*(S'*S') ≤ X*Y*(S*S)`, where the stocks `X` and `Y` after a trade or a payment
have rounded quotients in them. As one question this has products of too many factors. It falls apart into questions
with fewer: what both sides have is left out, the factors are compared in pairs, or a number goes between the sides.

All this is tried last, after everything else has failed.
-/
namespace Hence.Core.Tactic
open Lean Meta

theorem without_common {a b c x y : Nat} (ea : a = c*x) (eb : b = c*y) (h : x ≤ y) : a ≤ b := by
  rw [ea,eb]; exact Nat.mul_le_mul_left c h
theorem in_pairs {a b p q x y : Nat} (ea : a = p*q) (eb : b = x*y) (h : p ≤ x) (g : q ≤ y) : a ≤ b := by
  rw [ea,eb]; exact Nat.mul_le_mul h g
/-- `Z` is at most `k` times the one factor, and with the other factor at least `k` times the left side. -/
theorem through_factor {a b X Y Z k : Nat} (e : b = X*Y) (pos : Nat.blt 0 k = true) (h : Z ≤ k*X) (g : k*a ≤ Z*Y) :
    a ≤ b := by
  rw [e]
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans g ?_) (Nat.blt_eq.mp pos)
  rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right Y h
theorem times_divisor {a b d : Nat} (pos : 0 < d) (h : ¬d*b+1 ≤ d*a) : a ≤ b :=
  Nat.le_of_mul_le_mul_left (Nat.le_of_not_lt h) pos

private def L (n : Nat) : Expr := mkNatLit n
private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- The factors of a product as it is written. -/
private partial def factors (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  match bin? e ``HMul.hMul with | some (a,b) => factors b (factors a out) | none => out.push e
private def product (es : Array Expr) : Expr := match es[0]? with
  | some e => es.foldl mkNatMul e (start := 1)
  | none => L 1

/-- `D/Y` for a divisor `D` that the normal form may have multiplied out, such as `1000*Y - Y*f`. -/
private partial def over? (D Y : Expr) : Option Expr :=
  if D == Y then some (L 1) else
  let both := fun (op : Expr → Expr → Expr) (a b : Expr) => do return op (← over? a Y) (← over? b Y)
  match bin? D ``HSub.hSub, bin? D ``HAdd.hAdd with
  | some (a,b), _ => both mkNatSub a b
  | _, some (a,b) => both mkNatAdd a b
  | _, _ =>
    let (fs,own) := (factors D,factors Y)
    let rest := own.foldl (fun (r : Option (Array Expr)) y => r.bind fun r => (r.findIdx? (· == y)).map r.eraseIdxIfInBounds) (some fs)
    match rest with
    | some r => some (product r)
    | none =>
      -- `(x-y)*z` stands for one factor in `Y` and is one here as well
      fs.zipIdx.findSome? fun (f,i) => if f == D then none else (over? f Y).map fun g => product (#[g] ++ fs.eraseIdxIfInBounds i)

/-- `e` with 0 in place of the terms that `gone` names. -/
private partial def vanish (gone : Expr → Bool) (e : Expr) : Expr := Id.run do
  if gone e then return L 0
  let zero (e : Expr) := lit? e == some 0
  if let some (a,b) := bin? e ``HAdd.hAdd then
    let (a,b) := (vanish gone a,vanish gone b)
    return if zero a then b else if zero b then a else mkNatAdd a b
  if let some (a,b) := bin? e ``HSub.hSub then
    let (a,b) := (vanish gone a,vanish gone b)
    return if zero a || zero b then a else mkNatSub a b
  if let some (a,b) := bin? e ``HMul.hMul then
    let (a,b) := (vanish gone a,vanish gone b)
    return if zero a || zero b then L 0 else mkNatMul a b
  if let some (a,b) := bin? e ``HDiv.hDiv then
    let a := vanish gone a
    return if zero a then a else mkNatDiv a b
  return e

/-- The numbers that stand in a term, the greatest first. -/
private def numbers (e : Expr) : Array Nat :=
  ((heads (fun e => (lit? e).any fun n => 1 < n && n < 2^128) e).toArray.filterMap lit?).qsort (· > ·)

private def quotients (e : Expr) : Array Expr := (heads (fun e => (bin? e ``HDiv.hDiv).any (lit? ·.2 |>.isNone)) e).toArray

/-- `x*y ≤ X*Y`, where a quotient by `D` stands in one of the factors. If `Y` is a stock less what a trade pays out,
`D` is a multiple of `X` or less. If `X` is a stock and what a trade pays in, and `D = g*Y`, then the paid part `c`
has the product `g*c*Y`, whatever part of it leaves the stock. -/
private def byTrade (t a X Y : Expr) (attempt : MVarId → M Bool) : M (Option Expr) := do
  let ask (p : Expr) : M (Option Expr) := do
    if ← falsified p then return none
    let m ← mkFreshExprSyntheticOpaqueMVar p
    unless ← attempt m.mvarId! do return none
    return some (← instantiateMVars m)
  let some (_,b) := rel? t ``LE.le | return none
  let mut left := 4
  for (X,Y) in [(X,Y),(Y,X)] do
    let some e ← Mono.equal? b (mkNatMul X Y) | continue
    let mut middles : Array (Array Nat × (Nat → Expr)) := #[]
    for q in quotients Y do
      let some (N,D) := bin? q ``HDiv.hDiv | continue
      middles := middles.push (numbers (mkNatAdd N D),fun _ => D)
    for q in quotients X do
      let some (N,D) := bin? q ``HDiv.hDiv | continue
      let some g := over? D Y | continue
      -- rounded up it is one more
      let more (e : Expr) : Bool := match bin? e ``HAdd.hAdd with
        | some (x,y) => (x == q && lit? y == some 1) || (y == q && lit? x == some 1)
        | none => false
      let c := if (X.find? more).isSome then mkNatAdd q (L 1) else q
      let rest := vanish (fun e => more e || e == q) X
      middles := middles.push (numbers (mkNatAdd N D),fun k => mkNatAdd (mkNatMul (L k) rest) (mkNatMul g c))
    for (ks,Z) in middles do
      for k in ks.toList.eraseDups.take 4 ++ [1] do
        if left = 0 then return none
        let Z := Z k
        let (small,large) := (mkNatLE Z (mkNatMul (L k) X),mkNatLE (mkNatMul (L k) a) (mkNatMul Z Y))
        if (← falsified small) || (← falsified large) then continue
        left := left-1
        let some h ← ask small | continue
        let some g ← ask large | continue
        return some (mkAppN (mkConst ``through_factor) #[a,b,X,Y,Z,L k,e,yes,h,g])
  return none

/-- All choices of `n` elements, with the others. -/
private def choices (es : List Expr) : Nat → List (List Expr × List Expr)
  | 0 => [([],es)]
  | n+1 => match es with
    | [] => []
    | e :: es => (choices es n).map (fun (x,y) => (e :: x,y)) ++ (choices es (n+1)).map fun (x,y) => (x,e :: y)

/-- `x*S'*(y*S') ≤ X*S*(Y*S)` from `x*S' ≤ X*S` and `y*S' ≤ Y*S`: as many factors on each side. -/
private def byPairs (a b : Expr) (as bs : Array Expr) (attempt : MVarId → M Bool) : M (Option Expr) := do
  if as.size != bs.size || bs.size < 3 || 6 < bs.size then return none
  let compound (e : Expr) := !e.isFVar && (bin? e ``HMul.hMul).isNone && [``HAdd.hAdd,``HSub.hSub].any fun op => (bin? e op).isSome
  let some i := bs.findIdx? compound | return none
  let X := bs[i]!
  let n := bs.size/2
  let mut found : Array (Expr × Expr × Expr × Expr) := #[]
  for (ys,zs) in choices (bs.eraseIdxIfInBounds i).toList (n-1) do
    let (x,y) := (product (#[X] ++ ys.toArray),product zs.toArray)
    for (ps,qs) in choices as.toList n do
      let (p,q) := (product ps.toArray,product qs.toArray)
      unless found.contains (p,q,x,y) do found := found.push (p,q,x,y)
  -- Each stock is compared with its own value before, and two stocks stand in different pairs.
  let own := fun ((p,_,x,_) : Expr × Expr × Expr × Expr) =>
    (factors p).any (fun f => (X.find? (· == f)).isSome) && ((factors x).filter compound).size == 1
  let mut left := 3
  for (p,q,x,y) in found.filter own ++ found.filter (!own ·) do
    if left = 0 then return none
    let (first,second) := (mkNatLE p x,mkNatLE q y)
    if (← falsified first true) || (← falsified second true) then continue
    left := left-1
    let m ← mkFreshExprSyntheticOpaqueMVar first
    unless ← Verify.stageOf (do return m!"pair {← Verify.brief first}") <| attempt m.mvarId! do continue
    let n ← mkFreshExprSyntheticOpaqueMVar second
    unless ← Verify.stageOf (do return m!"pair {← Verify.brief second}") <| attempt n.mvarId! do continue
    let some ea ← Mono.equal? a (mkNatMul p q) | continue
    let some eb ← Mono.equal? b (mkNatMul x y) | continue
    return some (mkAppN (mkConst ``in_pairs) #[a,b,p,q,x,y,ea,eb,← instantiateMVars m,← instantiateMVars n])
  return none

private def timesDivisor (a b d pos : Expr) : M (Option Expr) := do
  let not := mkNatLE (mkNatAdd (mkNatMul d b) (L 1)) (mkNatMul d a)
  withLocalDeclD `h not fun h => do
    let mut more := #[h]
    for e in [a,b] do
      let (p,as) ← (do return (← Mono.reify e).norm : Mono.R _).run (← get).atoms
      modify ({· with atoms := as})
      for q in quotients e do
        let some (N,D) := bin? q ``HDiv.hDiv | continue
        unless D == d do continue
        let some i := as.findIdx? (· == q) | continue
        for (_,l) in p do
          unless l.contains i do continue
          let c := Mono.monomial as (l.erase i)
          for h in [mkAppN (mkConst ``quotient_low) #[N,d],mkAppN (mkConst ``quotient_high) #[N,d,pos]] do
            let some (u,v) := rel? (← inferType h) ``LE.le | continue
            more := more.push (mkAppN (mkConst ``scaled) #[c,u,v,h])
    let vs := (collectFVars {} (mkNatLE a b)).fvarIds.foldl (·.insert ·) ({} : VarSet)
    modify fun s => {s with facts := s.facts ++ more, focus := some vs}
    let some p ← refute ((← useful) ++ (← consequences 1)) | return none
    return some (mkAppN (mkConst ``times_divisor) #[a,b,d,pos,← mkLambdaFVars #[h] p])

/-- `y*(N/d) ≤ (M/d+1)*s`: both sides have a quotient by the same `d`. Times `d` their bounds are products of the
stocks, and the solver sees them only if they have the factors `y` and `s`, too. -/
def byDivisor (a b : Expr) : M (Option Expr) := do
  let divisor (q : Expr) := (bin? q ``HDiv.hDiv).map (·.2)
  let some d := (quotients a).findSome? fun q => (divisor q).filter fun d => (quotients b).any (divisor · == some d) | return none
  let some pos ← linear (mkNatLT (L 0) d) | return none
  let s ← get
  let r ← fun ref => limited 24000 (timesDivisor a b d pos ref)
  let as := (← get).atoms
  set {s with atoms := as}
  return r.join

/-- Closes `a ≤ b` for two products by questions with fewer factors. -/
def stocks (g : MVarId) (t : Expr) (attempt : MVarId → M Bool) : M Bool := g.withContext do
  let some (a,b) := rel? t ``LE.le | return false
  if (lit? a).isSome || (lit? b).isSome then return false
  if let some p ← Verify.stage "times the divisor" (byDivisor a b) then
    g.assign p
    return true
  -- The questions of this rule are not taken apart once more.
  if (← get).apart then return false
  let mut (as,bs,common) := (factors a,factors b,#[])
  for f in as do
    if let (some i,some j) := (as.findIdx? (· == f),bs.findIdx? (· == f)) then
      as := as.eraseIdxIfInBounds i; bs := bs.eraseIdxIfInBounds j; common := common.push f
  if as.isEmpty || bs.isEmpty then return false
  let (x,y) := (product as,product bs)
  let whole (h : Expr) : M (Option Expr) := do
    if x == a && y == b then return some h
    let c := product common
    let (some ea,some eb) := (← Mono.equal? a (mkNatMul c x),← Mono.equal? b (mkNatMul c y)) | return none
    return some (mkAppN (mkConst ``without_common) #[a,b,c,x,y,ea,eb,h])
  let s ← get
  set {s with apart := true}
  let r ← if bs.size == 2 then Verify.stage "through a factor" (byTrade (mkNatLE x y) x bs[0]! bs[1]! attempt)
    else Verify.stage "in pairs" (byPairs x y as bs attempt)
  modify ({· with apart := s.apart})
  let some h := r | return false
  let some h ← whole h | return false
  g.assign h
  return true

end Hence.Core.Tactic
