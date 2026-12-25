import Hence.Core.Tactic.Canonical

/-!
Comparisons for products. A product is bounded by comparing its factors, and the table only knows
the comparisons that were stated. Here the linear solver derives others from all facts together,
before anything is multiplied.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- A share of `c` is at most `c`: the dividend is `c` times something that is not above the divisor. -/
theorem quotient_factor {a b c r : Nat} (e : a = c*r) (h : r ≤ b) : a/b ≤ c := by
  rcases Nat.eq_zero_or_pos b with z | pos
  · rw [z,Nat.div_zero]; exact Nat.zero_le c
  · exact Nat.div_le_of_le_mul (by rw [e,Nat.mul_comm b c]; exact Nat.mul_le_mul_left c h)

/-- A proper share is smaller. -/
theorem quotient_below {a b c r : Nat} (e : a = c*r) (h : r+1 ≤ b) (pos : 1 ≤ c) : a/b+1 ≤ c :=
  Nat.div_lt_of_lt_mul (by rw [e,Nat.mul_comm b c]; exact Nat.mul_lt_mul_of_pos_left h pos)

/-- A proper share of something that is not above `d`, such as a part of `d` that was rounded down before. -/
theorem quotient_proper {a b c d r : Nat} (e : a = c*r) (h : r+1 ≤ b) (le : c ≤ d) (pos : 1 ≤ d) : a/b+1 ≤ d :=
  Nat.div_lt_of_lt_mul (by
    rw [e,Nat.mul_comm b d]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right r le) (Nat.mul_lt_mul_of_pos_left h pos))

private theorem dividend_le {a b c r : Nat} (e : a = c*r) (h : r ≤ b) : a ≤ c*b := e ▸ Nat.mul_le_mul_left c h

/-- A share that is rounded up is not larger either. Code rounds up in three ways. -/
theorem quotient_up {a b c r t : Nat} (e : a = c*r) (h : r ≤ b) (small : t+1 ≤ b) : (a+t)/b ≤ c :=
  Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
    have := dividend_le e h; rw [Nat.mul_comm b,Nat.succ_mul]; omega))
theorem quotient_up' {a b c r t : Nat} (e : a = c*r) (h : r ≤ b) (small : t+1 ≤ b) : (t+a)/b ≤ c :=
  Nat.add_comm a t ▸ quotient_up e h small
theorem quotient_less {a b c r : Nat} (e : a = c*r) (h : r ≤ b) (pos : 1 ≤ a) : (a-1)/b+1 ≤ c :=
  Nat.div_lt_of_lt_mul (by have := dividend_le e h; rw [Nat.mul_comm b]; omega)
/-- Without a word about `a`: the quotient is zero for `a = 0`. -/
theorem quotient_less' {a b c r : Nat} (e : a = c*r) (h : r ≤ b) (pos : 1 ≤ c) : (a-1)/b+1 ≤ c := by
  rcases Nat.eq_zero_or_pos a with z | some_
  · rw [z,Nat.zero_sub,Nat.zero_div]; exact pos
  · exact quotient_less e h some_
theorem quotient_rest {a b c r : Nat} (e : a = c*r) (h : r ≤ b) (rest : 1 ≤ a%b) : a/b+1 ≤ c := by
  have le := quotient_factor e h
  refine Nat.lt_of_le_of_ne le fun same => ?_
  have := dividend_le e h; have := Nat.div_add_mod a b
  rw [same,Nat.mul_comm b] at this; omega

/-- `a ≤ b` from the table, or else from all facts. Concrete values rule out most false questions. -/
def derivedLe (a b : Expr) : M (Option Expr) := do
  if let some p ← quickLe a b then return some p
  let goal := mkNatLE a b
  if let some r := (← get).asked[goal]? then return r
  if ← falsified goal then return none
  let r ← linear goal
  modify fun s => {s with asked := s.asked.insert goal r}
  return r

/-- Common factors of all monomials of `a`, each with the rest of `a`: every single one, all but one, and
all of them. So a share `997*(s*y)/d` is found as a share of `y`, however the product was written. If the
dividend has more of a monomial than `d`, a part of the number goes to the factor too: `15*a*y/(3*a+b)`
is a share of `5*y`. -/
def commonFactors (a d : Expr) : M (Array (Expr × Expr)) := do
  let ((r,t),as) ← (do return (← Mono.reify a,← Mono.reify d) : Mono.R _).run (← get).atoms
  modify ({· with atoms := as})
  let (p,t) := (r.norm,t.norm)
  let some (_,first) := p.head? | return #[]
  -- With multiplicity, so that `x*x*y` has the factor `x*x` too.
  let all := p.foldl (fun l (_,m) => (l.foldl (fun (out,m) i =>
    if m.contains i then (out ++ [i],m.erase i) else (out,m)) ([],m)).1) first
  let single := all.eraseDups
  let sets := (single.map ([·]) ++ single.map (all.erase ·) ++ [all]).filter (!·.isEmpty) |>.eraseDups
  let number := p.foldl (fun g (k,_) => Nat.gcd g k) 0
  let mut out := #[]
  for c in sets do
    let rest := p.map fun (k,m) => (k,c.foldl List.erase m)
    -- The least number that brings every monomial of the rest below the same one of the divisor.
    let k := rest.foldl (fun k (n,m) => match t.find? (·.2 == m) with
      | some (q,_) => max k ((n+q-1)/q)
      | none => k) 1
    let k := if number % k == 0 then k else 1
    let f := Mono.monomial as c
    out := out.push (if k == 1 then f else mkNatMul (mkNatLit k) f,Mono.build as (rest.map fun (n,m) => (n/k,m)))
  return out

/-- `commonFactors`, and the rest as the factor where it is a sum: `D*c+c` is `D+1` times `c`. -/
def factorPairs (a d : Expr) : M (Array (Expr × Expr)) := do
  let pairs ← commonFactors a d
  return pairs ++ pairs.filterMap fun (c,r) => if (bin? r ``HAdd.hAdd).isSome then some (r,c) else none

/-! A product of fractions `x/u` that are at most 1 each is at most 1, and less if one of them is less. -/
theorem fractions_le {r b x y u v : Nat} (e : r = x*y) (f : b = u*v) (h : x ≤ u) (k : y ≤ v) : r ≤ b := by
  rw [e,f]; exact Nat.mul_le_mul h k
theorem fractions_first {r b x y u v : Nat} (e : r = x*y) (f : b = u*v) (h : x+1 ≤ u) (k : y ≤ v) (pos : 1 ≤ v) : r+1 ≤ b := by
  rw [e,f]; exact Nat.mul_lt_mul_of_lt_of_le h k pos
theorem fractions_rest {r b x y u v : Nat} (e : r = x*y) (f : b = u*v) (h : x ≤ u) (k : y+1 ≤ v) (pos : 1 ≤ u) : r+1 ≤ b := by
  rw [e,f]; exact Nat.mul_lt_mul_of_le_of_lt h k pos

private partial def factorsOf (e : Expr) : List Expr := match bin? e ``HMul.hMul with
  | some (x,y) => factorsOf x ++ factorsOf y
  | none => [e]

/-- The ways to split off a factor of `e`, which may be a sum with a common factor. -/
def splits (e : Expr) : M (Array (Expr × Expr)) := do
  let build (l : List Expr) : Expr := match l with | [] => mkNatLit 1 | x :: xs => xs.foldl mkNatMul x
  if (bin? e ``HAdd.hAdd).isSome then return (← commonFactors e e).flatMap fun (c,r) => #[(c,r),(r,c)]
  let fs := factorsOf e
  return (fs.eraseDups.map fun x => (x,build (fs.erase x))).toArray

/-- `r ≤ b`, or `r+1 ≤ b` if `strict`, as it is stated, or for products from their factors. -/
partial def fractionsLe (r b : Expr) (strict : Bool) (fuel : Nat := 4) : M (Option Expr) := do
  let one := mkNatLit 1
  if let some h ← quickLe (if strict then mkNatAdd r one else r) b then return some h
  if fuel = 0 then return none
  let bs := (← splits b).filter fun (u,v) => lit? u != some 1 && lit? v != some 1
  if bs.isEmpty then return none
  for (x,y) in ← splits r do
    for (u,v) in bs do
      let proof (n : Name) (rest : Array Expr) : M (Option Expr) := do
        let some e ← Mono.equal? r (mkNatMul x y) | return none
        let some f ← Mono.equal? b (mkNatMul u v) | return none
        return some (mkAppN (mkConst n) (#[r,b,x,y,u,v,e,f] ++ rest))
      if strict then
        if let some h ← quickLe (mkNatAdd x one) u then
          if let some k ← fractionsLe y v false (fuel-1) then
            if let some pos ← derivedLe one v then
              if let some h ← proof ``fractions_first #[h,k,pos] then return some h
      let some h ← quickLe x u | continue
      let some k ← fractionsLe y v strict (fuel-1) | continue
      if strict then
        let some pos ← derivedLe one u | continue
        if let some h ← proof ``fractions_rest #[h,k,pos] then return some h
      else if let some h ← proof ``fractions_le #[h,k] then return some h
  if strict then return none else derivedLe r b

mutual
/-- Bounds of a quotient `q` by factors of its dividend: `u ≤ c` for `q`, or for `q+1` if the quotient is
a share rounded up or a proper share, each as `(u,c)` with the proof. -/
partial def quotientFactors (a b : Expr) : M (Array ((Expr × Expr) × Expr)) := do
  let one := mkNatLit 1
  let q := mkNatDiv a b
  let mut out := #[]
  for (c,r) in ← factorPairs a b do
    let some h ← (do if let some h ← restLe r b then return some h else fractionsLe r b false) | continue
    let some e ← Mono.equal? a (mkNatMul c r) | continue
    out := out.push ((q,c),mkAppN (mkConst ``quotient_factor) #[a,b,c,r,e,h])
    -- A proper share leaves something. Only a comparison that is stated counts here, since most shares are not proper.
    if (lit? r).isSome then continue
    let some lt ← fractionsLe r b true | continue
    let mut tops := #[(c,mkApp (mkConst ``Nat.le_refl) c)]
    if let some (a',b') := bin? c ``HDiv.hDiv then
      if (lit? b').isNone then
        for ((u,d),h) in ← quotientFactors a' b' do if u == c then tops := tops.push (d,h)
    for (d,le) in tops do
      let some pos ← derivedLe one d | continue
      out := out.push ((mkNatAdd q one,d),mkAppN (mkConst ``quotient_proper) #[a,b,c,d,r,e,lt,le,pos])
  if let some (A,k) := bin? a ``HSub.hSub then
    if lit? k == some 1 then
      for (c,r) in ← factorPairs A b do
        let some h ← restLe r b | continue
        let some pos ← derivedLe one c | continue
        let some e ← Mono.equal? A (mkNatMul c r) | continue
        out := out.push ((mkNatAdd q one,c),mkAppN (mkConst ``quotient_less') #[A,b,c,r,e,h,pos])
  return out

/-- `r ≤ d` for a rest that contains quotients: what is known about them comes from their own dividends. -/
partial def restLe (r d : Expr) : M (Option Expr) := do
  if let some h ← derivedLe r d then return some h
  let goal := mkNatLE r d
  let mut more := #[]
  for q in (heads (fun e => (bin? e ``HDiv.hDiv).any (lit? ·.2 |>.isNone)) r).toArray do
    let some (a,b) := bin? q ``HDiv.hDiv | continue
    for (_,h) in ← quotientFactors a b do more := more.push h
  if more.isEmpty || (← falsified goal) then return none
  let some h ← linear goal more | return none
  modify fun s => {s with asked := s.asked.insert goal (some h)}
  return some h
end

theorem share_up {q c : Nat} (h : q+1 ≤ 1+c) : q ≤ c := by omega

/-- Puts the bounds of a share that is rounded up into the table, where the bound of every term with it is
read. Other shares are bounded where they occur. -/
def recordShare (x d : Expr) : M Unit := do
  let some (_,k) := bin? x ``HSub.hSub | return
  unless lit? k == some 1 do return
  let q := mkNatDiv x d
  let tag := mkApp (mkConst `share) q
  if (← get).above.contains q || (← get).asked.contains tag then return
  let mut found := false
  for ((u,c),h) in ← quotientFactors x d do
    -- only what the rounding brings
    if u == q then continue
    let next := match bin? c ``HAdd.hAdd with
      | some (a,b) => if lit? a == some 1 then some b else if lit? b == some 1 then some a else none
      | none => none
    let (c,h) := match next with
      | some y => (y,if c == mkNatAdd (mkNatLit 1) y then mkAppN (mkConst ``share_up) #[q,y,h] else
          mkAppN (mkConst ``Nat.le_of_succ_le_succ) #[q,y,h])
      | none => (c,mkAppN (mkConst ``Nat.le_of_lt) #[q,c,h])
    found := true
    modify fun s => {s with
      above := s.above.insert q ((s.above.getD q #[]).push (c,h))
      below := s.below.insert c ((s.below.getD c #[]).push (q,h))
      hi := s.hi.erase q}
  unless found do modify fun s => {s with asked := s.asked.insert tag none}

/-- `u ≤ b` for a quotient `u`, or for `u+1`, if the quotient is a share of something not above `b`. -/
def shareLe (u b : Expr) : M (Option Expr) := do
  let one := mkNatLit 1
  let next (e : Expr) := (bin? e ``HAdd.hAdd).bind fun (q,k) => if lit? k == some 1 then some q else none
  let (q,strict) := match next u with | some q => (q,true) | none => (u,false)
  let some (A,d) := bin? q ``HDiv.hDiv | return none
  let C (n : Name) (as : Array Expr) := mkAppN (mkConst n) as
  -- `v ≤ b` from `v ≤ c+more`. The dividend `a` is the one without its rounding, `need` is what the
  -- rounding asks for, and the rule takes the factor, the rest and the proofs.
  let share (v a more : Expr) (need : M (Option Expr)) (rule : Expr → Expr → Expr → Expr → Expr → Expr) := do
    for (c,r) in ← commonFactors a d do
      -- The linear solver knows a share of a single unknown.
      if (lit? r).isSome then continue
      let c' := if lit? more == some 0 then c else mkNatAdd c more
      let some top ← derivedLe c' b | continue
      let some h ← restLe r d | continue
      let some m ← need | return none
      let some e ← Mono.equal? a (mkNatMul c r) | continue
      return some (C ``Nat.le_trans #[v,c',b,rule c r e h m,top])
    return none
  let zero := mkNatLit 0
  let free : M (Option Expr) := return some one
  if strict then
    if let some (a,k) := bin? A ``HSub.hSub then
      if lit? k == some 1 then
        return ← share u a zero (derivedLe one a) fun c r e h m => C ``quotient_less #[a,d,c,r,e,h,m]
    -- The bound has room for one more, the share is a proper one, or something was rounded off.
    if let some p ← share u A one free fun c r e h _ =>
        C ``Nat.succ_le_succ #[q,c,C ``quotient_factor #[A,d,c,r,e,h]] then return some p
    for (c,r) in ← commonFactors A d do
      if (lit? r).isSome then continue
      let some top ← derivedLe c b | continue
      let some pos ← derivedLe one c | continue
      let some h ← derivedLe (mkNatAdd r one) d | continue
      let some e ← Mono.equal? A (mkNatMul c r) | continue
      return some (C ``Nat.le_trans #[u,c,b,C ``quotient_below #[A,d,c,r,e,h,pos],top])
    return ← share u A zero (derivedLe one (mkNatMod A d)) fun c r e h m => C ``quotient_rest #[A,d,c,r,e,h,m]
  if let some p ← share u A zero free fun c r e h _ => C ``quotient_factor #[A,d,c,r,e,h] then return some p
  -- A proper share of `c` is below `c`, so it is at most `b` if `c` is at most `b+1`.
  for (c,r) in ← factorPairs A d do
    if (lit? r).isSome then continue
    let next := mkNatAdd b one
    let some top ← derivedLe c next | continue
    let some pos ← derivedLe one c | continue
    let some h ← derivedLe (mkNatAdd r one) d | continue
    let some e ← Mono.equal? A (mkNatMul c r) | continue
    return some (C ``Nat.le_of_succ_le_succ #[u,b,C ``Nat.le_trans #[mkNatAdd u one,c,next,C ``quotient_below #[A,d,c,r,e,h,pos],top]])
  let some (x,y) := bin? A ``HAdd.hAdd | return none
  if let some p ← share u x zero (derivedLe (mkNatAdd y one) d) fun c r e h m =>
      C ``quotient_up #[x,d,c,r,y,e,h,m] then return some p
  share u y zero (derivedLe (mkNatAdd x one) d) fun c r e h m => C ``quotient_up' #[y,d,c,r,x,e,h,m]

/-- Quotients by one divisor compare like their dividends. For numbers the linear solver knows it. -/
def quotientOrder (quotients : Array Expr) (limit : Nat := 12) : M (Array Expr) := do
  let mut out := #[]
  let mut asked := 0
  for i in [0:quotients.size] do
    for j in [0:quotients.size] do
      let (some (a,d),some (b,e)) := (bin? quotients[i]! ``HDiv.hDiv,bin? quotients[j]! ``HDiv.hDiv) | continue
      if i == j || d != e || (lit? d).isSome then continue
      if asked ≥ limit then return out
      asked := asked+1
      let goal := mkNatLE a b
      let h ← match ← derivedLe a b with
        | some h => pure (some h)
        | none => if ← falsified goal then pure none else do
          let more ← saturate goal
          if more.isEmpty then pure none else linear goal more
      if let some h := h then out := out.push (mkAppN (mkConst ``Nat.div_le_div_right) #[a,b,d,h])
  return out

theorem product_bounded {a b c r K : Nat} (e : a = c*r) (h : c ≤ K) (le : K*r ≤ b) : a ≤ b :=
  e ▸ Nat.le_trans (Nat.mul_le_mul_right r h) le
theorem product_below {a b c r K : Nat} (e : a = c*r) (h : c ≤ K) (le : K*r+1 ≤ b) : a+1 ≤ b :=
  e ▸ Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right r h)) le

/-- `u ≤ b` or `u+1 ≤ b` for a product `u`, with the greatest value of one factor in its place. What remains
is linear if the product has two factors: `n*y < 2^256*(n+m)` for a word `y` follows from
`(2^256-1)*n < 2^256*(n+m)`. -/
def boundedLe (u b : Expr) : M (Option Expr) := do
  let one := mkNatLit 1
  let (a,strict) := match bin? u ``HAdd.hAdd with
    | some (a,k) => if lit? k == some 1 then (a,true) else (u,false)
    | none => (u,false)
  if (bin? a ``HMul.hMul).isNone || (lit? b).isSome then return none
  for (c,r) in ← commonFactors a one do
    if (lit? r).isSome then continue
    let some (K,h) ← hi c | continue
    let K := mkNatLit K
    let most := mkNatMul K r
    let some le ← derivedLe (if strict then mkNatAdd most one else most) b | continue
    let some e ← Mono.equal? a (mkNatMul c r) | continue
    return some (mkAppN (mkConst (if strict then ``product_below else ``product_bounded)) #[a,b,c,r,K,e,h,le])
  return none

theorem excess_right (x K N : Nat) : (x+K)%N = (x + K%N)%N := (Nat.add_mod_mod ..).symm
theorem excess_left (x K N : Nat) : (K+x)%N = (K%N + x)%N := (Nat.mod_add_mod ..).symm

/-- `(x+K)%N` for a number `K` that is not below `N`. A difference `(x+N-b)%N` becomes such a sum once its
borrow `b` is zero. The answer is the smaller sum under the same remainder. -/
def excess? (x m : Expr) (N : Nat) : M (Option (Expr × Expr)) := do
  let some (a,b) := bin? x ``HAdd.hAdd | return none
  for (y,k,rule) in [(a,b,``excess_right),(b,a,``excess_left)] do
    let some K := lit? k | continue
    if K < N then continue
    let rest := mkNatLit (K%N)
    let sum := if K%N == 0 then y else if rule == ``excess_right then mkNatAdd y rest else mkNatAdd rest y
    -- For `K%N = 0` the sum is `y+0` or `0+y`. If `y` is a quotient, the kernel would unfold its division
    -- before it computes `y+0`, and a product with `2^256` in the dividend has no end.
    let zero := if K%N != 0 then none else
      some (mkApp (mkConst (if rule == ``excess_right then ``Nat.add_zero else ``Nat.zero_add)) y)
    let to := if rule == ``excess_right then mkNatAdd y rest else mkNatAdd rest y
    let mut pf ← mkExpectedTypeHint (mkAppN (mkConst rule) #[y,k,m]) (mkNatEq (mkNatMod x m) (mkNatMod to m))
    if let some z := zero then
      let F := .lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default
      pf ← mkEqTrans pf (← mkExpectedTypeHint (← mkCongrArg F z) (mkNatEq (mkNatMod to m) (mkNatMod y m)))
    return some (sum,← mkExpectedTypeHint pf (mkNatEq (mkNatMod x m) (mkNatMod sum m)))
  return none

/-- `x < d` for a divisor that is no number. The quotient is zero then. Only cheap rules are tried, because
every quotient asks. -/
def belowDivisor (x d : Expr) : M (Option Expr) := do
  let next := mkNatAdd x (mkNatLit 1)
  match ← derivedLe next d with
  | some p => return some p
  | none => boundedLe next d

/-- Comparisons between a factor on the left and a factor on the right of the same inequality of
products: from `n*a ≤ v*b` and `v < n` follows something about `a` and `b`. The answer is the table
of comparisons together with them. -/
def withFactors (types : Array Expr) (limit : Nat := 8) : M State := do
  let factors (e : Expr) : M (Array Expr) := do
    let (r,as) ← (Mono.reify e).run (← get).atoms
    modify ({· with atoms := as})
    let used := r.norm.foldl (fun l (_,m) => if m.length < 2 then l else l ++ m.eraseDups) ([] : List Nat)
    return used.eraseDups.toArray.map (as[·]!)
  let mut asked := 0
  let mut done : Array (Expr × Expr) := #[]
  let mut table ← get
  for t in types do
    let some (l,r) := rel? t ``LE.le <|> rel? t ``LT.lt | continue
    let xs ← factors l
    if xs.isEmpty then continue
    let ys ← factors r
    for x in xs do
      for y in ys do
        if asked ≥ limit then return table
        if x == y || done.contains (x,y) || done.contains (y,x) then continue
        done := done.push (x,y)
        let mut open_ := false
        for (a,b) in [(x,y),(y,x)] do
          -- The strict form says more, and one of the two is enough.
          for u in [mkNatAdd a (mkNatLit 1),a] do
            if (← quickLe u b).isSome then break
            open_ := true
            if let some h ← derivedLe u b then
              table := {table with
                above := table.above.insert u ((table.above.getD u #[]).push (b,h))
                below := table.below.insert b ((table.below.getD b #[]).push (u,h))}
              break
        if open_ then asked := asked+1
  return table

end Hence.Core.Tactic
