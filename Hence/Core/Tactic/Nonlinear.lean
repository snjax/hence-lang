import Hence.Core.Tactic.Derived

/-!
Nonlinear facts for the linear solver. Every product is expanded over a common set of monomials,
quotients by a term get their two defining inequalities, and known comparisons are multiplied by
the cofactors that occur.
-/
namespace Hence.Core.Tactic
open Lean Meta

private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)


/-- Maximal polynomial subterms with a product of two unknowns, and everything inside atoms. -/
partial def products (e : Expr) (acc : ExprSet := {}) (inside := false) : ExprSet := Id.run do
  if e.hasLooseBVars then return acc
  let sum := (bin? e ``HAdd.hAdd).isSome || (bin? e ``HMul.hMul).isSome || (bin? e ``HPow.hPow).isSome
  if sum then
    if acc.contains e then return acc
    let acc := if inside || !product e then acc else acc.insert e
    match e with
    | .app (.app _ a) b => return products b (products a acc true) true
    | _ => return acc
  match e with
  | .app f a => return products a (products f acc)
  | .mdata _ a => return products a acc
  | _ => return acc
where
  constant (e : Expr) : Bool := (lit? e).isSome ||
    match bin? e ``HPow.hPow, bin? e ``HMul.hMul with
    | some (a,b), _ => constant a && constant b
    | _, some (a,b) => constant a && constant b
    | _, _ => false
  product (e : Expr) : Bool :=
    match bin? e ``HMul.hMul, bin? e ``HAdd.hAdd, bin? e ``HPow.hPow with
    | some (a,b), _, _ => (!constant a && !constant b) || product a || product b
    | _, some (a,b), _ => product a || product b
    | _, _, some (a,_) => !constant a
    | _, _, _ => false

theorem quotient_low (a b : Nat) : a/b*b ≤ a := Nat.div_mul_le_self a b
theorem quotient_high (a b : Nat) (pos : 0 < b) : a+1 ≤ a/b*b+b := div_above a b pos
/-- Two ordered pairs: `(K-x)*(b-a)` is not negative. -/
theorem rearranged {x K a b : Nat} (h : x ≤ K) (k : a ≤ b) : x*b + K*a ≤ x*a + K*b := by
  obtain ⟨d,rfl⟩ := Nat.le.dest h
  obtain ⟨e,rfl⟩ := Nat.le.dest k
  simp only [Nat.add_mul,Nat.mul_add]
  have := Nat.zero_le (d*e)
  omega

theorem quotient_factor {a b c r : Nat} (e : a = c*r) (h : r ≤ b) : a/b ≤ c := by
  rcases Nat.eq_zero_or_pos b with z | pos
  · rw [z,Nat.div_zero]; exact Nat.zero_le c
  · exact Nat.div_le_of_le_mul (by rw [e,Nat.mul_comm b c]; exact Nat.mul_le_mul_left c h)
theorem scaled_eq (c : Nat) {a b : Nat} (h : a = b) : a*c = b*c := congrArg (· * c) h
theorem scaled (c : Nat) {a b : Nat} (h : a ≤ b) : a*c ≤ b*c := Nat.mul_le_mul_right c h
theorem difference (c : Nat) {a b : Nat} (h : b ≤ a) : (a-b+b)*c = a*c := by
  rw [Nat.sub_add_cancel h]
theorem difference' (a b c : Nat) : a*c ≤ (a-b+b)*c := Nat.mul_le_mul_right c (by omega)
theorem remainder (a b : Nat) : a/b*b + a%b = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a b
theorem remainder_lt (a b : Nat) (pos : 0 < b) : a%b+1 ≤ b := Nat.mod_lt a pos

/-- A product with a bounded sum is largest in the middle, so a large product has a large sum. -/
theorem sum_of_product {x y n t : Nat} (h : n ≤ x*y) (e : Nat.blt (t*t) (4*n) = true) : t+1 ≤ x+y := by
  have e : t*t < 4*n := Nat.le_of_ble_eq_true e
  have key : 4*(x*y) ≤ (x+y)*(x+y) := by
    rcases Nat.le_total x y with l | l
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
      grind
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
      grind
  refine Nat.lt_of_not_le fun small => ?_
  have := Nat.mul_le_mul small small
  omega

/-- The largest number whose square is at most `n`. -/
def root (n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in (List.range (n.log2/2+1)).reverse do
    if (r+2^i)*(r+2^i) ≤ n then r := r+2^i
  return r

theorem zero_part {s k m r : Nat} (h : s = 0) (e : s = k*m + r) (pos : 0 < k) : m = 0 := by
  rcases Nat.mul_eq_zero.mp (by omega : k*m = 0) with z | z
  · omega
  · exact z
theorem zero_factor {a m : Nat} {Q : Prop} (rest : m = 0 → Q) (h : a*m = 0) : a = 0 ∨ Q :=
  (Nat.mul_eq_zero.mp h).imp id rest
theorem zero_multiple {k m r : Nat} (h : m = 0) (e : k = m*r) : k = 0 := by rw [e,h,Nat.zero_mul]

/-- `m = 0 → x = 0 ∨ y = 0 ∨ ..` for a product `m` of the factors `x`, `y`, .. -/
private def someFactor (as : Array Expr) : List Nat → Option (Expr × Expr)
  | [] => none
  | [i] => some (mkNatEq as[i]! (L 0),.lam `h (mkNatEq as[i]! (L 0)) (.bvar 0) .default)
  | i :: l => do
    let (q,pf) ← someFactor as l
    let m := Mono.monomial as l
    return (mkOr (mkNatEq as[i]! (L 0)) q,C ``zero_factor #[as[i]!,m,q,pf])

/-- Cofactors of each atom in the monomials of a sum. -/
private def cofactors (as : Array Expr) (p : Mono.P) : Array (Expr × Expr) := Id.run do
  let mut out := #[]
  for (_,l) in p do
    if l.length > 1 then
      for i in l.eraseDups do
        out := out.push (as[i]!,Mono.monomial as (l.erase i))
  return out

/-- Facts without the definitions that are already substituted everywhere. -/
def useful : M (Array Expr) := do
  let s ← get
  let types ← s.facts.mapM fun f => (inferType f : MetaM Expr)
  let mut out := #[]
  for h : i in [0:s.facts.size] do
    let own := match eq? types[i]! with
      | some (a,b) => [a,b].find? fun v => (s.defs[v]?).isSome &&
          !(types.zipIdx.any fun (t,j) => j != i && (t.find? (· == v)).isSome)
      | none => none
    let far := s.focus.any fun vs => (collectFVars {} types[i]!).fvarIds.any (!vs.contains ·)
    if own.isNone && !far && numeric types[i]! then out := out.push s.facts[i]
  return out

/-- `m` without the factors of `l`, if it has them all. -/
def without (m l : List Nat) : Option (List Nat) :=
  l.foldl (fun r i => r.bind fun r => if r.contains i then some (r.erase i) else none) (some m)

/-- A comparison that needs no new question to the solver. -/
def knownLe (a b : Expr) : M (Option Expr) := do
  if let some p ← quickLe a b then return some p
  return ((← get).asked[mkNatLE a b]?).join

/-- `a^k ≤ X` and `X < b^k` compare `a` with `b`. -/
private def roots : M (Array Expr) := do
  let power (e : Expr) : Option (Expr × Nat) := match bin? e ``HPow.hPow, bin? e ``HMul.hMul with
    | some (x,k), _ => (lit? k).map (x,·)
    | _, some (x,y) => if x == y then some (x,0) else none
    | _, _ => none
  let mut low := #[]
  let mut high := #[]
  for f in ← useful do
    let t ← inferType f
    if let some (a,b) := rel? t ``LE.le then
      if let some (x,k) := power a then low := low.push (x,k,b,f)
      if let some (X,one) := bin? a ``HAdd.hAdd then
        if let (some 1,some (y,k)) := (lit? one,power b) then high := high.push (y,k,X,f)
    if let some (a,b) := rel? t ``LT.lt then
      if let some (y,k) := power b then high := high.push (y,k,a,f)
  let mut out := #[]
  for (x,k,X,f) in low do
    for (y,l,Y,g) in high do
      if k == l && X == Y && (lit? x).isNone then
        out := out.push (if k = 0 then C ``root_lt_square #[x,y,X,f,g] else C ``root_lt #[x,y,X,L k,f,g])
  return out

/-- Nonlinear consequences of the facts. A higher level multiplies more comparisons. -/
def consequences (level : Nat) : M (Array Expr) := do
  let mut types := #[]
  let mut out : Array Expr := #[]
  for f in ← useful do
    let t ← inferType f
    -- a bounded power bounds its root, which no linear solver sees
    if let some (m,_) := rel? t ``LE.le <|> rel? t ``LT.lt then
      let base := match bin? m ``HPow.hPow, bin? m ``HMul.hMul with
        | some (x,_), _ => some x
        | _, some (x,y) => if x == y then some x else none
        | _, _ => none
      if let some x := base then
        if let some (_,p) ← hi x then out := out.push p
    types := types.push t
    -- Read off the fact itself: a table of bounds knows a product only in one order of its factors.
    let low := match rel? t ``LE.le, rel? t ``LT.lt with
      | some (n,m), _ => (lit? n).map (·,m)
      | _, some (n,m) => (lit? n).map (·+1,m)
      | _, _ => none
    if let some (n,m) := low then
      if let some (x,y) := bin? m ``HMul.hMul then
        if 4 < n && (lit? x).isNone && (lit? y).isNone then
          out := out.push (C ``sum_of_product #[x,y,L n,L (root (4*n-1)),f,yes])
  out := out ++ (← roots)
  let table ← if level < 2 then get else withFactors types
  let mut atoms := (← get).atoms
  let mut pairs : Array (Expr × Expr) := #[]
  let mut seen : ExprSet := {}
  let mut queue : Array Expr := #[]
  -- Quotients by a term, and quotients of products that stay below a factor.
  let quots := types.foldl (fun acc t => heads (fun e => (bin? e ``HDiv.hDiv).isSome) t acc) {}
  for q in quots.toArray do
    let some (a,b) := bin? q ``HDiv.hDiv | continue
    if (lit? b).isNone then
      out := out.push (C ``quotient_low #[a,b])
      let (l,p) ← lo b
      if 0 < l then out := out.push (C ``quotient_high #[a,b,C ``pos_of_lo #[b,L l,p,yes]])
      pairs := pairs.push (q,b)
    if let some (x,y) := bin? a ``HMul.hMul then
      if let some h ← derivedLe x b then out := out.push (C ``mul_div_le_right #[x,y,b,h])
      if let some h ← derivedLe y b then out := out.push (C ``mul_div_le_left #[x,y,b,h])
    else if (lit? b).isNone then
      -- The same for a product that was multiplied out: a factor of every monomial.
      let (r,as) ← (Mono.reify a).run atoms
      atoms := as
      let p := r.norm
      if let (_,l) :: _ := p then
        for i in l.eraseDups do
          unless p.all fun (_,m) => m.contains i do continue
          let rest := Mono.build atoms (p.map fun (c,m) => (c,m.erase i))
          if let some h ← linear (mkNatLE rest b) then
            if let some e ← Mono.equal? a (mkNatMul atoms[i]! rest) then
              out := out.push (C ``quotient_factor #[a,b,atoms[i]!,rest,e,h])
  let mods := types.foldl (fun acc t => heads (fun e => (bin? e ``HMod.hMod).isSome) t acc) {}
  for r in mods.toArray do
    let some (a,b) := bin? r ``HMod.hMod | continue
    if (lit? b).isNone then
      out := out.push (C ``remainder #[a,b])
      let (l,p) ← lo b
      if 0 < l then
        let pos := C ``pos_of_lo #[b,L l,p,yes]
        out := (out.push (C ``remainder_lt #[a,b,pos])).push (C ``quotient_high #[a,b,pos])
      let q := mkNatDiv a b
      unless pairs.contains (q,b) do pairs := pairs.push (q,b)
  for t in types do queue := (products t).toArray ++ queue
  for f in out do queue := queue ++ (products (← inferType f)).toArray
  let mut round := 0
  -- Every monomial, also those of one factor: a cofactor that occurs is worth a comparison.
  let mut monos : ExprSet := {}
  let mut lists : Array (List Nat) := #[]
  while round < 3 do
    let mut fresh := #[]
    for e in queue do
      unless seen.contains e do
        seen := seen.insert e
        let (r,as) ← (Mono.expand? e).run atoms
        atoms := as
        let p ← match r with
          | some (p,_,_) => pure p
          | none =>
            let (r,as) ← (Mono.reify e).run atoms
            atoms := as
            pure r.norm
        for (_,l) in p do
          let m := Mono.monomial atoms l
          unless l.isEmpty || monos.contains m do
            monos := monos.insert m
            lists := lists.push l
        fresh := fresh ++ cofactors atoms p
    -- A difference `u-v` with cofactor `c`, where products of `u*c` with one more factor `r` occur:
    -- then `r` is compared under `c*(u-v)`, and the difference is taken apart under `c*r`.
    if round ≤ 1 then
      for (t,c) in pairs ++ fresh do
        if let some (u,_) := bin? t ``HSub.hSub then
          let (((p,q),i),as) ← (do
            return (((← Mono.reify u).norm,(← Mono.reify c).norm),← Mono.index t) : Mono.R _).run atoms
          atoms := as
          let (some (_,l),[(1,c)]) := (p.find? (!·.2.isEmpty),q) | continue
          for m in lists do
            if let some [r] := without m (Mono.merge l c) then
              fresh := (fresh.push (t,Mono.monomial atoms (Mono.put r c))).push
                (atoms[r]!,Mono.monomial atoms (Mono.put i c))
    let mut new := #[]
    for c in fresh do
      unless pairs.contains c do
        pairs := pairs.push c
        new := new.push c
    queue := #[]
    let start := out.size
    -- Differences.
    for (t,c) in new do
      if let some (a,b) := bin? t ``HSub.hSub then
        match ← knownLe b a with
        | some h => out := out.push (C ``difference #[c,a,b,h])
        | none => out := out.push (C ``difference' #[a,b,c])
    -- Comparisons of factors.
    if round < level then
      let factors := pairs.foldl (fun (acc : ExprSet) c => acc.insert c.1) {}
      let mut used : ExprSet := {}
      for (t,c) in pairs do
        if out.size > 160 then break
        let succ := mkNatAdd t (L 1)
        let mut rel := #[]
        for (v,h) in table.above.getD succ #[] do rel := rel.push (succ,v,v,h)
        for (v,h) in table.above.getD t #[] do rel := rel.push (t,v,v,h)
        for (u,h) in table.below.getD t #[] do
          let base := match bin? u ``HAdd.hAdd with
            | some (x,k) => if lit? k == some 1 then x else u
            | none => u
          rel := rel.push (u,t,base,h)
        for (u,v,other,h) in rel do
          let known := pairs.contains (other,c)
          let quotient := quots.contains t || quots.contains other
          let simple := factors.contains other || other.isFVar || quots.contains other
          let fits := match level with
            | 1 => known || (quotient && simple) || ((lit? other).isSome && monos.contains c)
            | 2 => simple
            | _ => true
          unless fits do continue
          let pf := C ``scaled #[c,u,v,h]
          unless used.contains pf do
            used := used.insert pf
            out := out.push pf
    for f in out[start:] do queue := queue ++ (products (← inferType f)).toArray
    if queue.isEmpty then break
    round := round+1
  -- An equation between sums, times a cofactor of one of its unknowns. As two comparisons of
  -- single unknowns, which the tables hold, it would lose the other terms.
  let mut scaledUp := 0
  for f in ← useful do
    let some (a,b) := eq? (← inferType f) | continue
    if (bin? a ``HAdd.hAdd).isNone && (bin? b ``HAdd.hAdd).isNone then continue
    let own := linearAtoms b (linearAtoms a)
    let mut done : ExprSet := {}
    for (t,c) in pairs do
      if scaledUp ≥ 12 then break
      if own.contains t && !done.contains c && (lit? c).isNone then
        done := done.insert c
        scaledUp := scaledUp+1
        out := out.push (C ``scaled_eq #[c,a,b,f])
  -- `x ≤ K` and `a ≤ b` together, where the products of `x` with all of `a` and `b` occur.
  let mut ordered : Array (Expr × Expr × Expr) := #[]
  for t in types do
    for d in (heads (fun e => (bin? e ``HSub.hSub).isSome) t).toArray do
      if let some (b,a) := bin? d ``HSub.hSub then
        unless ordered.any fun (u,v,_) => u == a && v == b do
          if let some h ← knownLe a b then ordered := ordered.push (a,b,h)
  for f in ← useful do
    if let some (a,b) := rel? (← inferType f) ``LE.le then
      if (lit? a).isNone && (lit? b).isNone then ordered := ordered.push (a,b,f)
  let mut count := 0
  for (a,b,h) in ordered do
    let ((p,q),as) ← (do return ((← Mono.reify a).norm,(← Mono.reify b).norm) : Mono.R _).run atoms
    atoms := as
    let own := (p ++ q).filterMap fun (_,l) => if l.isEmpty then none else some l
    let some l := own.head? | continue
    for m in lists do
      let some [r] := without m l | continue
      if count ≥ 12 then break
      unless own.all fun l => lists.contains (Mono.merge l [r]) do continue
      let x := atoms[r]!
      if let some (K,k) ← hi x then
        count := count+1
        out := out.push (C ``rearranged #[x,L K,a,b,k,h])
  -- A sum is zero: then each of its products is, one of the factors, and what is a multiple of it.
  let mut empty := 0
  for f in ← useful do
    let some (s,z) := eq? (← inferType f) | continue
    unless lit? z == some 0 do continue
    let (r,as) ← (Mono.reify s).run atoms
    atoms := as
    for (k,l) in r.norm do
      if k = 0 || l.length < 2 || empty ≥ 12 then continue
      let m := Mono.monomial atoms l
      let rest := Mono.build atoms (r.norm.filter (·.2 != l))
      let some e ← Mono.equal? s (mkNatAdd (mkNatMul (L k) m) rest) | continue
      let zero := C ``zero_part #[s,L k,m,rest,f,e,C ``lit_lt #[L 0,L k,yes]]
      let some (q,pf) := someFactor atoms l | continue
      out := out.push (← mkExpectedTypeHint (mkApp pf zero).headBeta q)
      empty := empty+1
      for n in lists do
        if empty ≥ 12 then break
        let some c := without n l | continue
        if c.isEmpty then continue
        let (n,c) := (Mono.monomial atoms n,Mono.monomial atoms c)
        let some e ← Mono.equal? n (mkNatMul m c) | continue
        out := out.push (C ``zero_multiple #[n,m,c,zero,e])
        empty := empty+1
  modify ({· with atoms := atoms})
  for m in monos.toArray do
    unless (bin? m ``HMul.hMul).isSome do continue
    let (l,p) ← lo m
    if 0 < l then out := out.push p
    if let some (_,p) ← hi m then out := out.push p
  return out

/-- A contradiction between facts, after expansion of all products in them. If differences are
left as unknowns and that is not enough, products by them are taken apart. -/
def refute (facts : Array Expr) : M (Option Expr) := do
  let expand (apart : Bool) : M (Array Expr) := facts.mapM fun f => do
    (← canonical (← instantiateMVars (← inferType f)) apart).mkCast f
  let flat ← expand false
  if let some p ← omega? (← prune flat).toList (mkConst ``False) then return some p
  let byDifference (e : Expr) : Bool := match bin? e ``HMul.hMul with
    | some (a,b) => (bin? a ``HSub.hSub).isSome || (bin? b ``HSub.hSub).isSome
    | none => false
  unless (← flat.mapM fun f => inferType f).any fun t => (t.find? byDifference).isSome do return none
  omega? (← prune (← expand true)).toList (mkConst ``False)

end Hence.Core.Tactic
