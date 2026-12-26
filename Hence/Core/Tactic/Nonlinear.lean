import Hence.Core.Tactic.Derived
import Hence.Core.Tactic.Shares
import Hence.Core.Tactic.Digit
import Hence.Core.Tactic.Rates
import Hence.Core.Tactic.Powers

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
/-- What a division by a number cuts off is less than the number. -/
theorem part_above (x k : Nat) (pos : 0 < k) : x+1 ≤ k*(x/k)+k := Nat.lt_mul_div_succ x pos
theorem quotient_high (a b : Nat) (pos : 0 < b) : a+1 ≤ a/b*b+b := div_above a b pos
/-- Two ordered pairs: `(K-x)*(b-a)` is not negative. -/
theorem rearranged {x K a b : Nat} (h : x ≤ K) (k : a ≤ b) : x*b + K*a ≤ x*a + K*b := by
  obtain ⟨d,rfl⟩ := Nat.le.dest h
  obtain ⟨e,rfl⟩ := Nat.le.dest k
  simp only [Nat.add_mul,Nat.mul_add]
  have := Nat.zero_le (d*e)
  omega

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

/-- A comparison that needs no new question to the solver. -/
def knownLe (a b : Expr) : M (Option Expr) := do
  if let some p ← quickLe a b then return some p
  return ((← get).asked[mkNatLE a b]?).join

/-- `a^k ≤ X` and `X < b^k` compare `a` with `b`. -/
private def roots : M (Array Expr) := do
  -- the flag says that the power is a product
  let power (e : Expr) : Option (Expr × Bool × Nat) := match bin? e ``HPow.hPow with
    | some (x,k) => (lit? k).map (x,false,·)
    | none => (chain? e).map fun (x,k) => (x,true,k)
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
        out := out.push (C (if k.1 then ``root_lt_chain else ``root_lt) #[x,y,X,L k.2,f,g])
  return out

/-- The upper part `T/(K*m)` of a quotient `T/K`, against the quotient itself. -/
theorem upper_low {T U K D m : Nat} (e : U = T) (h : D = K*m) : m*(U/D) ≤ T/K := by
  rw [e,h,← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le _ _
theorem upper_high {T U K D m : Nat} (pos : 0 < m) (e : U = T) (h : D = K*m) : T/K + 1 ≤ m*(U/D) + m := by
  rw [e,h,← Nat.div_div_eq_div_mul]
  have := Nat.lt_mul_div_succ (T/K) pos; rw [Nat.mul_add,Nat.mul_one] at this; exact this
/-- A comparison of the dividend with a multiple of the divisor speaks about the quotient. -/
theorem word_reached {T U K D m : Nat} (some_ : 0 < K) (e : U = T) (h : D = K*m) (le : D ≤ U) : m ≤ T/K :=
  (Nat.le_div_iff_mul_le some_).mpr (by rw [Nat.mul_comm,← h,← e]; exact le)
theorem word_missed {T U K D m : Nat} (some_ : 0 < K) (e : U = T) (h : D = K*m) (lt : U < D) : T/K + 1 ≤ m :=
  (Nat.div_lt_iff_lt_mul some_).mpr (by rw [Nat.mul_comm,← h,← e]; exact lt)

/-- For the low word `T/K%m` of a quotient by an unknown number: the normal form of `T/K/m` is `T/(K*m)`, and that of
`m ≤ T/K` is `K*m ≤ T`. The linear solver sees no quotient `T/K` there. -/
private def upperWords (facts : Array (Expr × Expr)) (quots mods : Array Expr) : M (Array Expr) := do
  let mut out := #[]
  let mut seen : ExprSet := {}
  for r in mods do
    let some (A,m) := bin? r ``HMod.hMod | continue
    let some (T,K) := bin? A ``HDiv.hDiv | continue
    unless (lit? m).any (1 < ·) && (lit? K).isNone && !seen.contains A do continue
    seen := seen.insert A
    let parts (U D : Expr) : M (Option (Expr × Expr)) := do
      if (lit? D).isSome || (lit? U).isSome then return none
      let some h ← productIs D K m | return none
      let some e ← Mono.equal? U T | return none
      return some (e,h)
    for q in quots do
      let some (U,D) := bin? q ``HDiv.hDiv | continue
      let some (e,h) ← parts U D | continue
      out := (out.push (C ``upper_low #[T,U,K,D,m,e,h])).push (C ``upper_high #[T,U,K,D,m,C ``lit_lt #[L 0,m,yes],e,h])
    let (l,p) ← lo K
    if l = 0 then continue
    let pos := C ``pos_of_lo #[K,L l,p,yes]
    for (t,f) in facts do
      if let some (D,U) := rel? t ``LE.le then
        if let some (e,h) ← parts U D then out := out.push (C ``word_reached #[T,U,K,D,m,pos,e,h,f])
      if let some (U,D) := rel? t ``LT.lt then
        if let some (e,h) ← parts U D then out := out.push (C ``word_missed #[T,U,K,D,m,pos,e,h,f])
  return out

theorem nonzero_left {x y : Nat} (h : 0 < x*y) : 0 < x := Nat.pos_of_ne_zero fun z => by rw [z,Nat.zero_mul] at h; exact Nat.lt_irrefl 0 h
theorem nonzero_right {x y : Nat} (h : 0 < x*y) : 0 < y := nonzero_left (Nat.mul_comm x y ▸ h)

/-- The factors of a product that is not zero are not zero either, each with a proof. The linear solver takes a product
for one unknown and does not see that. -/
private partial def positiveFactors (e pos : Expr) (acc : Array (Expr × Expr) := #[]) : Array (Expr × Expr) :=
  match bin? e ``HMul.hMul with
  | some (x,y) => positiveFactors y (C ``nonzero_right #[x,y,pos]) (positiveFactors x (C ``nonzero_left #[x,y,pos]) acc)
  | none => if (lit? e).isSome then acc else acc.push (e,pos)

/-- A term without the number that it is multiplied by, such as the difference in `10^27*(a-b)`. -/
private def bare (c : Expr) : Expr := match bin? c ``HMul.hMul with
  | some (k,x) => if (lit? k).isSome then x else if (lit? x).isSome then k else c
  | none => c

/-- The differences in a term, but not those that something is divided by. -/
private partial def outside (e : Expr) (acc : ExprSet) : ExprSet :=
  if e.hasLooseBVars then acc else
  match bin? e ``HDiv.hDiv <|> bin? e ``HMod.hMod with
  | some (x,_) => outside x acc
  | none =>
    let acc := if (bin? e ``HSub.hSub).isSome then acc.insert e else acc
    match e with
    | .app f a => outside a (outside f acc)
    | _ => acc

/-- `1 ≤ b` for a divisor that is a difference, by linear arithmetic. The factors in a divisor have the order of the table of
unknowns, and `x*u` would be another unknown than `u*x` in the facts. So these are written with the products of `b`. -/
private def positive? (b : Expr) : M (Option Expr) := do
  let goal := mkNatLE (L 1) b
  if ← falsified goal then return none
  let facts := #[mkApp (mkConst ``Nat.zero_le) b] ++ (← get).facts
  let facts := (← alike facts).getD facts
  omega? (← connected facts goal).toList goal

/-- A polynomial with the two parts of a difference in place of the difference. A product with `a-b` is taken apart into
those with `a` and with `b`, so these are the ones that have to occur for it to be of use. -/
private partial def bothParts (e : Expr) : Expr :=
  if let some (a,b) := bin? e ``HMul.hMul then mkNatMul (bothParts a) (bothParts b)
  else if let some (a,b) := bin? e ``HAdd.hAdd <|> bin? e ``HSub.hSub then mkNatAdd (bothParts a) (bothParts b)
  else e

/-- Nonlinear consequences of the facts. A higher level multiplies more comparisons. -/
def consequences (level : Nat) : M (Array Expr) := do
  let mut types := #[]
  let mut out : Array Expr := #[]
  let facts ← useful
  let stated ← facts.mapM fun f => inferType f
  for f in facts do
    let t ← inferType f
    -- a bounded power bounds its root, which no linear solver sees
    if let some (m,_) := rel? t ``LE.le <|> rel? t ``LT.lt then
      if let some x := (bin? m ``HPow.hPow).map (·.1) <|> (chain? m).map (·.1) then
        if let some (_,p) ← hi x then out := out.push p
    types := types.push t
    -- Read off the fact itself: a table of bounds knows a product only in one order of its factors.
    let low := match rel? t ``LE.le, rel? t ``LT.lt with
      | some (n,m), _ => (lit? n).map (·,m)
      | _, some (n,m) => (lit? n).map (·+1,m)
      | _, _ => none
    if let some (n,m) := low then
      if let some (x,y) := bin? m ``HMul.hMul then
        if 0 < n then
          let pos := C ``Nat.lt_of_lt_of_le #[L 0,L n,m,C ``lit_lt #[L 0,L n,yes],f]
          for (v,h) in positiveFactors m pos do
            unless stated.contains (mkNatLT (L 0) v) do out := out.push h
        if 4 < n && (lit? x).isNone && (lit? y).isNone then
          out := out.push (C ``sum_of_product #[x,y,L n,L (root (4*n-1)),f,yes])
  out := out ++ (← roots) ++ (← neighbours facts types)
  let table ← if level < 2 then get else withFactors types
  let mut atoms := (← get).atoms
  let mut pairs : Array (Expr × Expr) := #[]
  let mut seen : ExprSet := {}
  let mut queue : Array Expr := #[]
  -- Quotients by a term, and quotients of products that stay below a factor.
  let quots := types.foldl (fun acc t => heads (fun e => (bin? e ``HDiv.hDiv).isSome) t acc) {}
  -- The choices that are divided, such as a part of the smaller of two numbers.
  let mut choices : ExprSet := {}
  for q in quots.toArray do
    let some (a,b) := bin? q ``HDiv.hDiv | continue
    choices := heads (·.isAppOfArity ``ite 5) a choices
    if (lit? b).isNone then
      out := out.push (C ``quotient_low #[a,b])
      let (l,p) ← lo b
      -- That a difference is not zero says a fact about its two numbers, and no table has it for the difference.
      let low ← if 0 < l then pure (some (l,p)) else if (bin? (bare b) ``HSub.hSub).isNone then pure none else do
        pure ((← positive? b).map ((1,·)))
      if let some (l,p) := low then out := out.push (C ``quotient_high #[a,b,C ``pos_of_lo #[b,L l,p,yes]])
      pairs := pairs.push (q,b)
    if let some (x,y) := bin? a ``HMul.hMul then
      if let some h ← derivedLe x b then out := out.push (C ``mul_div_le_right #[x,y,b,h])
      if let some h ← derivedLe y b then out := out.push (C ``mul_div_le_left #[x,y,b,h])
    if (lit? b).isNone then
      -- The same for any other factor of the whole dividend, however the product was written.
      let known ← out.mapM fun h => inferType h
      for ((u,c),h) in ← quotientFactors a b do
        unless known.contains (mkNatLE u c) do out := out.push h
      out := out ++ (← shareBounds a b)
  out := out ++ (← quotientOrder quots.toArray)
  let mods := types.foldl (fun acc t => heads (fun e => (bin? e ``HMod.hMod).isSome) t acc) {}
  out := out ++ (← upperWords (types.zip facts) quots.toArray mods.toArray)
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
  -- Divisors that the facts also have outside of the quotients, as a side of a comparison or in a product. From
  -- `N/d < 2^256` follows `N < 2^256*d`, and a fact such as `d ≤ N/2^256` needs just that. A divisor has a fixed order of its
  -- terms, so differences are compared by their form.
  let mut elsewhere : ExprSet := {}
  let differs := quots.toArray.filterMap fun q => (bin? q ``HDiv.hDiv).bind fun (_,b) =>
    if (bin? (bare b) ``HSub.hSub).isSome then some b else none
  unless differs.isEmpty do
    let mut forms : ExprSet := {}
    for d in (types.foldl (fun s t => outside t s) {}).toArray do
      let (f,as) ← (canonicalForm d true).run atoms
      atoms := as
      forms := forms.insert f
    for b in differs do
      let (f,as) ← (canonicalForm (bare b) true).run atoms
      atoms := as
      if forms.contains f then elsewhere := elsewhere.insert b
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
      let {defs,names,..} ← get
      for (t,c) in pairs do
        if out.size > 160 then break
        let succ := mkNatAdd t (L 1)
        let mut rel := #[]
        let above := table.above.getD t #[]
        -- Of several numbers above one factor the least says all. The table has those that the facts state. The bound of a
        -- share can be less than each of them, or stand in no fact: it comes from the pool that the share is taken from.
        let written := above.foldl (init := none) fun (m : Option Nat) (v,_) => match lit? v, m with
          | some k, some n => some (min k n)
          | some k, none => some k
          | none, m => m
        let own ← if written.isSome || quots.contains t then hi t else pure none
        let own := own.filter fun (K,_) => written.all (K < ·)
        let least := own.map (·.1) <|> written
        for (v,h) in table.above.getD succ #[] do
          unless (lit? v).any fun k => least.any (· < k) do rel := rel.push (succ,v,v,h)
        let mut open_ := own.isNone
        for (v,h) in above do
          if (lit? v).isSome then
            unless open_ && lit? v == least do continue
            open_ := false
          rel := rel.push (t,v,v,h)
        if let some (K,h) := own then rel := rel.push (t,L K,L K,h)
        -- The greatest value of a quotient by a number, such as a rate, is computed and stands in no table. The same
        -- for a remainder: `t ≤ x % 2^256` makes the fact `t < 2^256` redundant, and only the first one is kept. And for
        -- a choice that is divided, such as the smaller of two words: the facts are about the two, not about the one that
        -- is taken. The products with every other choice would only make the questions longer.
        let byNumber (op : Name) (e : Expr) := (bin? e op).any (lit? ·.2 |>.isSome)
        let computed := byNumber ``HDiv.hDiv t || choices.contains t || above.any (byNumber ``HMod.hMod ·.1)
        if computed && !above.any (lit? ·.1 |>.isSome) then
          if let some (K,h) ← hi t then rel := rel.push (t,L K,L K,h)
        -- A tenth of a gain is at most the gain. That is no fact, since it is always true, so no table has it.
        -- With the number, since a rate can come back as a factor: `3*(x/30)` is at most `x` too. A gain that is a
        -- product counts only where the whole product with `c` occurs: at the last level it would come too late, after
        -- many that nobody needs.
        let mut gain := none
        if let some (x,k) := bin? t ``HDiv.hDiv then
          if (lit? k).isSome then
            let mut occurs := factors.contains x || x.isFVar
            unless occurs do
              let (whole,as) ← (Mono.reify (bothParts (mkNatMul x c))).run atoms
              atoms := as
              occurs := whole.norm.all fun (_,l) => l.isEmpty || monos.contains (Mono.monomial as l)
            if occurs then
              rel := rel.push (mkNatMul k t,x,x,mkApp2 (mkConst ``Nat.mul_div_le) x k)
              -- the other side is needed less often: a loop that halves `x` keeps `y < (x+1)*c`
              if level ≥ 2 && (lit? k).any (0 < ·) then
                rel := rel.push (mkNatAdd x (L 1),mkNatAdd (mkNatMul k t) k,x,C ``part_above #[x,k,C ``lit_lt #[L 0,k,yes]])
              gain := some x
        for (u,h) in table.below.getD t #[] do
          let base := match bin? u ``HAdd.hAdd with
            | some (x,k) => if lit? k == some 1 then x else u
            | none => u
          rel := rel.push (u,t,base,h)
        for (u,v,other,h) in rel do
          -- a word that has a value stands in no other fact, and its products would take the place of others
          if names && other.isFVar && defs.contains other then continue
          let known := pairs.contains (other,c)
          let quotient := quots.contains t || quots.contains other
          let simple := factors.contains other || other.isFVar || quots.contains other
          let fits := match level with
            | 1 => known || (quotient && simple) || ((lit? other).isSome && (monos.contains c || quots.contains t && elsewhere.contains c))
            | 2 => simple
            | _ => true
          unless fits || gain == some other do continue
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
  let (parts,as) ← boundedSums (types.zip facts) quots.toArray atoms
  atoms := as
  out := out ++ parts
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
left as unknowns and that is not enough, products by them are taken apart. Most questions have no answer,
and to prove every expansion takes much longer than to ask, so the solver sees the expanded facts first. -/
def refute (facts : Array Expr) : M (Option Expr) := do
  let types ← facts.mapM fun f => do instantiateMVars (← inferType f)
  let attempt (apart : Bool) : M (Array Expr × Option Expr) := do
    let (flat,as) ← (types.mapM (canonicalForm · apart)).run (← get).atoms
    modify ({· with atoms := as})
    if ← satisfied ((pruned flat).map (flat[·]!)) then return (flat,none)
    let proofs ← (facts.zip types).mapM fun (f,t) => do (← canonical t apart).mkCast f
    return (flat,← omega? (← prune proofs).toList (mkConst ``False))
  let (flat,r) ← attempt false
  if r.isSome then return r
  let byDifference (e : Expr) : Bool := match bin? e ``HMul.hMul with
    | some (a,b) => (bin? a ``HSub.hSub).isSome || (bin? b ``HSub.hSub).isSome
    | none => false
  unless flat.any fun t => (t.find? byDifference).isSome do return none
  return (← attempt true).2

end Hence.Core.Tactic
