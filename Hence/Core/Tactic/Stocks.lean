import Hence.Core.Tactic.Compare
import Hence.Core.Tactic.Derived

/-!
The value of a share must not fall: `x*y*(S'*S') ≤ X*Y*(S*S)`, where the stocks `X` and `Y` after a trade or a payment
have rounded quotients in them. As one question this has products of too many factors. It falls apart into questions
with fewer: what both sides have is left out, each stock is compared alone, or a number goes between the sides.

All this is tried last, after everything else has failed.
-/
namespace Hence.Core.Tactic
open Lean Meta

theorem without_common {a b c x y : Nat} (ea : a = c*x) (eb : b = c*y) (h : x ≤ y) : a ≤ b := by
  rw [ea,eb]; exact Nat.mul_le_mul_left c h
theorem of_equal {a b u w : Nat} (ea : a = u) (eb : b = w) (h : u ≤ w) : a ≤ b := by rw [ea,eb]; exact h
theorem mul_grows {u w u' w' : Nat} (h : u ≤ w) (g : u' ≤ w') : u*u' ≤ w*w' := Nat.mul_le_mul h g
theorem add_grows {u w u' w' : Nat} (h : u ≤ w) (g : u' ≤ w') : u+u' ≤ w+w' := Nat.add_le_add h g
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
private def byTrade (t a : Expr) (bs : Array Expr) (attempt : MVarId → M Bool) : M (Option Expr) := do
  let ask (p : Expr) : M (Option Expr) := do
    if ← falsified p then return none
    let m ← mkFreshExprSyntheticOpaqueMVar p
    unless ← attempt m.mvarId! do return none
    return some (← instantiateMVars m)
  let some (_,b) := rel? t ``LE.le | return none
  let mut left := 4
  -- Each factor with the product of the others, both ways.
  let mut sides : Array (Expr × Expr) := #[]
  for i in [0:bs.size] do
    let (f,rest) := (bs[i]!,product (bs.eraseIdxIfInBounds i))
    for side in [(rest,f),(f,rest)] do unless sides.contains side do sides := sides.push side
  for (X,Y) in sides do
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
      -- or the price says what the whole stock has to be
      middles := middles.push (#[],fun _ => mkNatMul g c)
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

/-- For each unknown of `P` the term that stands at its place in `Q`. In a product the factors may have another order: then
the one belongs to an unknown that contains it, since a stock after a payment is computed from the stock before. -/
private partial def places (P Q : Expr) (known : Array (Expr × Expr)) : Option (Array (Expr × Expr)) := do
  let whole := fun (P Q : Expr) => match known.find? (·.1 == P) with
    | some (_,q) => if q == Q then some known else none
    | none => some (known.push (P,Q))
  if (bin? P ``HMul.hMul).isSome then
    let (ps,qs) := (factors P,factors Q)
    if ps.size != qs.size then none else
    let mut (known,rest) := (known,qs)
    for p in ps do
      let i ← (rest.findIdx? fun q => p.hasFVar && (q.find? (· == p)).isSome) <|> (if rest.isEmpty then none else some 0)
      known ← places p rest[i]! known
      rest := rest.eraseIdxIfInBounds i
    return known
  match bin? P ``HAdd.hAdd, bin? Q ``HAdd.hAdd with
  | some (a,b), some (x,y) => places b y (← places a x known)
  | some _, none => none
  | none, _ => if (lit? P).isSome then (if P == Q then some known else none) else whole P Q

/-- `P ≤ Q` for a sum of products `P` whose unknowns grow, with the two sides. `up` has for an unknown `u ≤ w` with its proof. -/
private partial def grows (up : Array (Expr × Expr × Expr × Expr)) (P : Expr) : Expr × Expr × Expr :=
  if let some (_,u,w,h) := up.find? (·.1 == P) then (u,w,h) else
  let both := fun (op : Expr → Expr → Expr) (rule : Name) (a b : Expr) =>
    let ((u,w,h),(u',w',h')) := (grows up a,grows up b)
    (op u u',op w w',mkAppN (mkConst rule) #[u,w,u',w',h,h'])
  match bin? P ``HMul.hMul, bin? P ``HAdd.hAdd with
  | some (a,b), _ => both mkNatMul ``mul_grows a b
  | _, some (a,b) => both mkNatAdd ``add_grows a b
  | _, _ => (P,P,mkApp (mkConst ``Nat.le_refl) P)

/-- `P(x,y,..)*S'^d ≤ P(X,Y,..)*S^d` for a sum `P` of products with `d` factors: it is enough that `x*S' ≤ X*S` holds for
each of the stocks alone. That is what a deposit or a payout in proportion to the shares gives. -/
private def byRatio (a b : Expr) (as bs : Array Expr) (attempt : MVarId → M Bool) : M (Option Expr) := do
  let times (e : Expr) (es : Array Expr) := (es.filter (· == e)).size
  let compound (e : Expr) := [``HAdd.hAdd,``HSub.hSub].any fun op => (bin? e op).isSome
  let distinct (es : Array Expr) := es.foldl (fun (r : Array Expr) e => if r.contains e then r else r.push e) #[]
  let mut left := 2
  for S in distinct bs do
    if compound S then continue
    let d := times S bs
    if d < 2 then continue
    for S' in distinct as do
      if times S' as != d || S' == S then continue
      let (P,Q) := (product (as.filter (· != S')),product (bs.filter (· != S)))
      let some pairs := places P Q #[] | continue
      if left = 0 then return none
      let goals := pairs.map fun (x,X) => (x,mkNatMul x S',mkNatMul X S)
      if ← goals.anyM fun (_,u,w) => falsified (mkNatLE u w) true then continue
      left := left-1
      let mut up := #[]
      for (x,u,w) in goals do
        let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLE u w)
        unless ← Verify.stageOf (do return m!"stock {← Verify.brief (mkNatLE u w)}") <| attempt m.mvarId! do break
        up := up.push (x,u,w,← instantiateMVars m)
      if up.size != goals.size then continue
      let (u,w,h) := grows up P
      let some ea ← Mono.equal? a u | continue
      let some eb ← Mono.equal? b w | continue
      return some (mkAppN (mkConst ``of_equal) #[a,b,u,w,ea,eb,h])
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

/-- The unknowns of a sum of products. -/
private partial def leaves (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  match (bin? e ``HMul.hMul).or (bin? e ``HAdd.hAdd) with
  | some (x,y) => leaves y (leaves x out)
  | none => if out.contains e then out else out.push e

/-- `m*m + 2*m*n + n*n ≤ (a+m)*(a+m)` for a rounded share `n ≤ a`, such as what a fee leaves of an amount: the left side
grows with `n`, so the bound can stand in its place. -/
def byShare (a b : Expr) : M (Option Expr) := do
  let mut up := #[]
  for q in leaves a do
    let some (N,d) := bin? q ``HDiv.hDiv | continue
    if let some ((_,c),h) := (← quotientFactors N d).find? (·.1.1 == q) then up := up.push (q,q,c,h)
  if up.isEmpty then return none
  let (u,w,h) := grows up a
  unless u == a do return none
  let goal := mkNatLE w b
  if ← falsified goal true then return none
  let some p ← proveLe w b | return none
  return some (mkAppN (mkConst ``Nat.le_trans) #[a,w,b,h,p])

theorem within_bound {a b v c x y : Nat} (h : a ≤ v) (ea : v = c*x) (eb : b = c*y) (le : x ≤ y) : a ≤ b :=
  Nat.le_trans h (without_common ea eb le)

/-- `a ≤ c*y` from a known `a ≤ c*x`, where `x ≤ y` is left to show. So each person's part stays below what a common index
gives, `counted ≤ staked*index`, when the index grows. The solver takes this step itself if `x ≤ y` is known, but nothing says that
somebody has to ask for it. -/
private def byBound (a b : Expr) (attempt : MVarId → M Bool) : M (Option Expr) := do
  for (v,h) in (← get).above.getD a #[] do
    if (lit? v).isSome || v == b then continue
    let some (c,x,y) ← commonFactor? v b | continue
    if x == y || (lit? y).isSome then continue
    if ← falsified (mkNatLE x y) then continue
    let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLE x y)
    unless ← attempt m.mvarId! do continue
    let some ea ← Mono.equal? v (mkNatMul c x) | continue
    let some eb ← Mono.equal? b (mkNatMul c y) | continue
    return some (mkAppN (mkConst ``within_bound) #[a,b,v,c,x,y,h,ea,eb,← instantiateMVars m])
  return none

/-- What a search for a root says about the number after its result: it is no solution any more. -/
theorem root_reaches {a c w : Nat} {ps : List Nat} (h : Math.Top (Math.Convex.Below ⟨a :: ps,0,c⟩) w) (le : a ≤ 1) :
    c ≤ (w+1) * Math.Poly.eval ps (w+1) := by
  have := h.next
  simp only [Math.Convex.Below,Math.Poly.eval,Nat.zero_mul,Nat.zero_add,Nat.not_le] at this
  omega

/-- `level ≤ b` if the greatest `w` with `P(w) < level` was searched for: then `level ≤ P(w+1)`, and `P(w+1) ≤ b` may hold
since `b` has a whole amount where `P` has what the fee leaves of it. So a pool computes the stock that has to stay. -/
def byRoot (a b : Expr) : M (Option Expr) := do
  for (p,h) in (← get).raw do
    let_expr Math.Top Q w := p | continue
    let_expr Math.Convex.Below f := Q | continue
    let_expr Math.Convex.mk ps m c := f | continue
    let some (_,first :: more) := ps.listLit? | continue
    unless lit? m == some 0 && (lit? first).any (· ≤ 1) do continue
    let some e ← Mono.equal? a c | continue
    let next := mkNatAdd w (L 1)
    let value := mkNatMul next (more.foldr (fun c rest => mkNatAdd c (mkNatMul next rest)) (L 0))
    let reached ← mkExpectedTypeHint (← mkAppM ``root_reaches #[h,← mkDecideProof (mkNatLE first (L 1))]) (mkNatLE c value)
    let q ← match ← byShare value b with
      | some q => pure q
      | none =>
        let some q ← proveLe value b | continue
        pure q
    return some (mkAppN (mkConst ``of_equal) #[a,b,c,b,e,mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) b,
      mkAppN (mkConst ``Nat.le_trans) #[c,value,b,reached,q]])
  return none

theorem paid_out (u v : Nat) (h : v ≤ u) : u - (u - v) = v := Nat.sub_sub_self h

/-- `u - (u - v)` is `v` if `v ≤ u`: a pool pays `u - v` out and takes that from its stock `u`. The result is the statement with
`v` in this place, and the proof that both are equal. -/
def paidOut (t : Expr) : M (Expr × Option Expr) := do
  let mut (t,proof) := (t,none)
  let twice (e : Expr) := (bin? e ``HSub.hSub).any fun (u,d) => (bin? d ``HSub.hSub).any (·.1 == u)
  for e in (heads twice t).toArray do
    let some (u,d) := bin? e ``HSub.hSub | continue
    let some (_,v) := bin? d ``HSub.hSub | continue
    let some le ← linear (mkNatLE v u) | continue
    let motive := .lam `n (mkConst ``Nat) (t.replace fun x => if x == e then some (.bvar 0) else none) .default
    let step ← mkCongrArg motive (mkApp3 (mkConst ``paid_out) u v le)
    proof ← match proof with | none => pure (some step) | some p => some <$> mkEqTrans p step
    t := motive.beta #[v]
  return (t,proof)

/-- Closes `a ≤ b` for two products by questions with fewer factors. -/
partial def stocks (g : MVarId) (t : Expr) (attempt : MVarId → M Bool) : M Bool := g.withContext do
  let within (a b : Expr) : M Bool := do
    if (← get).apart then return false
    let s ← get
    set {s with apart := true}
    let r ← Verify.stage "within a known bound" (byBound a b attempt)
    modify ({· with apart := s.apart})
    let some p := r | return false
    g.assign (← mkExpectedTypeHint p t)
    return true
  if let some (a,b) := rel? t ``LT.lt then return ← within (mkNatAdd a (L 1)) b
  let some (a,b) := rel? t ``LE.le | return false
  if (lit? a).isSome || (lit? b).isSome then return false
  if let (t',some eq) ← paidOut t then
    let m ← mkFreshExprSyntheticOpaqueMVar t'
    unless ← stocks m.mvarId! t' attempt do return false
    g.assign (← mkEqMPR (← mkExpectedTypeHint eq (← mkEq t t')) (← instantiateMVars m))
    return true
  if let some p ← Verify.stage "times the divisor" (byDivisor a b) then
    g.assign p
    return true
  if let some p ← Verify.stage "bound of a share" (byShare a b) then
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
  if let some h ← Verify.stage "after a search" (byRoot x y) then
    let some h ← whole h | return false
    g.assign h
    return true
  if ← within a b then return true
  let s ← get
  set {s with apart := true}
  let mut r ← if bs.size < 3 then pure none else Verify.stage "one ratio" (byRatio x y as bs attempt)
  if r.isNone && 1 < bs.size && bs.size < 5 then r ← Verify.stage "through a factor" (byTrade (mkNatLE x y) x bs attempt)
  if r.isNone && !common.isEmpty then
    let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLE x y)
    if ← Verify.stage "without the common factor" (attempt m.mvarId!) then r := some (← instantiateMVars m)
  modify ({· with apart := s.apart})
  let some h := r | return false
  let some h ← whole h | return false
  g.assign h
  return true

end Hence.Core.Tactic
