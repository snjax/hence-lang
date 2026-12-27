import Hence.Core.Tactic.Limbs
import Hence.Core.Tactic.Termwise
import Hence.Core.Tactic.Sums
import Hence.Core.Tactic.Report
import Hence.Core.Tactic.Return

/-! Comparisons as side conditions of the normal form. -/
namespace Hence.Core.Tactic
open Lean Meta

private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)



/-- Proves `a ≤ b` from a fact that is this comparison times a positive monomial. The factor is
read off: every monomial of the comparison must occur in the fact, multiplied by it. -/
def cancel (a b : Expr) : M (Option Expr) := do
  let run {α : Type} (k : Mono.R α) : M α := do
    let (r,as) ← k.run (← get).atoms
    modify ({· with atoms := as})
    return r
  let strict := (bin? a ``HAdd.hAdd).bind fun (x,k) => if lit? k == some 1 then some x else none
  let own := ((← run (Mono.reify a)).norm ++ (← run (Mono.reify b)).norm).filterMap fun (_,l) =>
    if l.isEmpty then none else some l
  let some lead := (← run (Mono.reify a)).norm.foldl (fun (r : Option (List Nat)) (_,l) =>
    if l.length > (r.getD []).length then some l else r) none | return none
  let mut tried : List (List Nat) := []
  for f in (← get).facts do
    let p ← inferType f
    let some (u,v) := (rel? p ``LE.le).or ((rel? p ``LT.lt).or (eq? p)) | continue
    let there := ((← run (Mono.reify u)).norm ++ (← run (Mono.reify v)).norm).map (·.2)
    for m in there do
      let some c := without m lead | continue
      if c.isEmpty || tried.contains c then continue
      unless own.all fun l => there.contains (Mono.merge l c) do continue
      tried := c :: tried
      let k := Mono.monomial (← get).atoms c
      let mut used := [f]
      for e in [u,v] do
        if let some (_,_,h) ← run (Mono.expand? e) then used := h :: used
      -- `x*k < b*k` needs no sign of `k`.
      if let some x := strict then
        let mut more := used
        for m in there.eraseDups do
          if (without m c).isNone then
            let (n,h) ← lo (Mono.monomial (← get).atoms m)
            if 0 < n then more := h :: more
        for e in [mkNatMul x k,mkNatMul b k] do
          if let some (_,_,h) ← run (Mono.expand? e) then more := h :: more
        if let some h ← omega? more (mkNatLT (mkNatMul x k) (mkNatMul b k)) then
          return some (C ``Nat.lt_of_mul_lt_mul_right #[k,x,b,h])
      let (n,h) ← lo k
      let pos ← if 0 < n then pure (some (C ``pos_of_lo #[k,L n,h,yes])) else do
        -- With the factor 0 every monomial that has it is 0. The fact may exclude that.
        let mut more := used
        for m in there.eraseDups do
          let whole := Mono.monomial (← get).atoms m
          match without m c with
          | some r =>
            let r := Mono.monomial (← get).atoms r
            if let some (H,h) ← hi r then
              more := C ``Nat.mul_le_mul_right #[r,L H,k,h] :: more
              if let some (_,_,h) ← run (Mono.expand? (mkNatMul r k)) then more := h :: more
          | none =>
            let (n,h) ← lo whole
            if 0 < n then more := h :: more
        omega? more (mkNatLT (L 0) k)
      let some pos := pos | continue
      used := pos :: used
      for e in [mkNatMul a k,mkNatMul b k] do
        if let some (_,_,h) ← run (Mono.expand? e) then used := h :: used
      if let some h ← omega? used (mkNatLE (mkNatMul a k) (mkNatMul b k)) then
        return some (C ``Nat.le_of_mul_le_mul_right #[a,b,k,h,pos])
  return none

/-- A monomial that divides every monomial of both sides, and the sides without it. -/
def commonFactor? (a b : Expr) : M (Option (Expr × Expr × Expr)) := do
  let run {α : Type} (k : Mono.R α) : M α := do
    let (r,as) ← k.run (← get).atoms
    modify ({· with atoms := as})
    return r
  let (p,q) := ((← run (Mono.reify a)).norm,(← run (Mono.reify b)).norm)
  let first :: more := (p ++ q).map (·.2) | return none
  let meet (l m : List Nat) : List Nat := (l.foldl (fun (out,m) i => if m.contains i then (i :: out,m.erase i) else (out,m)) ([],m)).1.reverse
  let c := more.foldl meet first
  if c.isEmpty || p.isEmpty || q.isEmpty then return none
  let as := (← get).atoms
  let part (p : Mono.P) := Mono.build as (p.map fun (k,l) => (k,c.foldl List.erase l))
  return some (Mono.monomial as c,part p,part q)

/-- Proves `a ≤ b` from the products of the facts about its variables. -/
def multiplied (a b : Expr) : M (Option Expr) := do
  let goal := mkNatLE a b
  if (products goal).isEmpty then return none
  let s ← get
  let not := mkNatLE (mkNatAdd b (L 1)) a
  let r ← withLocalDeclD `h not fun h => do
    let vs := (collectFVars {} goal).fvarIds.foldl (·.insert ·) ({} : VarSet)
    modify ({· with facts := s.facts.push h, focus := some vs})
    let facts := (← useful) ++ (← consequences 1)
    let some p ← refute facts | return none
    return some (C ``Nat.le_of_not_lt #[b,a,← mkLambdaFVars #[h] p])
  let as := (← get).atoms
  set {s with atoms := as}
  return r

/-- The same with an effort of its own. Most comparisons have no such proof, and with long sums the products are so
many that one question would use up what the whole path has. An error in it says nothing about the path either. -/
def someProducts (a b : Expr) : M (Option Expr) := do
  let s ← get
  let r ← fun ref => limited 12000 (multiplied a b ref)
  if r.isNone then set s
  return r.join

theorem below_multiple {A D K : Nat} (pos : 0 < D) (h : A/D < K) : A < K*D := (Nat.div_lt_iff_lt_mul pos).mp h

/-- `A < K*D` from `A/D < K`, for a number `K`. Only if a fact is about the quotient `A/D`: then this bound is often
known, and the one of the product would need a multiplication of two inequalities. -/
def belowMultiple? (A b : Expr) (prove : Expr → Expr → M (Option Expr)) : M (Option Expr) := do
  let some (k,D) := bin? b ``HMul.hMul | return none
  unless (lit? k).isSome && (lit? D).isNone do return none
  let q := mkNatDiv A D
  unless ← (← get).facts.anyM fun f => return ((← inferType f).find? (· == q)).isSome do return none
  let some pos ← prove (L 1) D | return none
  let some h ← prove (mkNatAdd q (L 1)) k | return none
  return some (C ``below_multiple #[A,D,k,pos,h])

/-- Whether the comparison, with the canonical form `form`, asks if a number is a word although the code computes its high
word as well. The code does so because the number may have two words, and what it then tests about the high one is a fact:
if that is zero, the table of bounds knows that the number is a word. A search among products finds nothing else, and
it uses up all its effort. -/
private def twoWords (b form : Expr) : M Bool := do
  unless lit? b == some EVM.modulus || lit? b == some (EVM.modulus-1) do return false
  let {atoms,long,..} ← get
  long.toArray.anyM fun x => return (← (canonicalForm (mkNatLE (mkNatAdd x (L 1)) b)).run atoms).1 == form

/-- `a ≤ b`, by the cheap rules first. -/
partial def proveLe (a b : Expr) : M (Option Expr) := do
  if let some p ← quickLe a b then return some p
  if let some p ← partsLe a b then return some p
  let goal := mkNatLE a b
  if let some r := (← get).asked[goal]? then return r
  if (← get).undecided.contains goal then return none
  let route ← IO.mkRef "start"
  Verify.stageOf (do return m!"compare, {← route.get}: {← Verify.brief goal}") <| do
  let models := (← get).models.size
  route.set s!"models {models}"
  -- Remainders by different numbers are not comparable.
  if let (some (_,m),some (_,n)) := (bin? a ``HMod.hMod,bin? b ``HMod.hMod) then
    if (lit? m).isSome && (lit? n).isSome && lit? m != lit? n then return none
  if ← falsified goal then route.set s!"models {models} falsified"; return none
  if let some p ← shareLe a b then route.set "share"; return ← note goal (some p)
  let direct ← linear goal
  if direct.isNone then
    let known ← returns a b
    unless known.isEmpty do if let some p ← linear goal known then route.set "return"; return ← note goal (some p)
  if direct.isNone && (lit? b).isSome then if ← unlikely goal then route.set s!"models {models} unlikely"; return ← note goal none
  if direct.isNone then if let some p ← sumsLe? a b then route.set "sums"; return ← note goal (some p)
  route.set s!"models {models} direct {direct.isSome}"
  let direct ← if direct.isSome then pure direct else boundedLe a b
  let direct ← if direct.isSome then pure direct else termwise? a b
  let direct ← match direct, bin? a ``HAdd.hAdd with
    | none, some (A,k) => if lit? k == some 1 then belowMultiple? A b proveLe else pure none
    | _, _ => pure direct
  let r ← match direct with
    | some p => pure (some p)
    | none =>
      let more ← saturate goal
      match ← if more.isEmpty then pure none else linear goal more with
      | some p => pure (some p)
      | none =>
        -- Parts of two numbers compare like the numbers.
        match bin? a ``HDiv.hDiv, bin? b ``HDiv.hDiv with
        | some (A,k), some (B,k') =>
          if k == k' then return ← note goal ((← proveLe A B).map fun h => C ``Nat.div_le_div_right #[A,B,k,h])
          cancel a b
        | _, _ => cancel a b
  let r ← match r with
    | some p => pure (some p)
    | none => match ← commonFactor? a b with
      | some (g,x,y) => do
        let some h ← proveLe x y | pure none
        let some ea ← Mono.equal? a (mkNatMul g x) | pure none
        let some eb ← Mono.equal? b (mkNatMul g y) | pure none
        pure (some (C ``common_factor #[a,b,g,x,y,ea,eb,h]))
      | none => pure none
  route.set s!"{← route.get}, more {r.isSome}"
  let r ← if r.isNone then do
      if (← Verify.stage "falsified" <| falsified goal true) || (← get).inside then pure none
      else
        -- The same comparison with its factors in another order has the same answer.
        let {atoms,spent,asked,..} ← get
        let (form,atoms) ← (canonicalForm goal).run atoms
        modify ({· with atoms})
        if (spent[form]?.bind (asked[·]?)) == some none then route.set s!"{← route.get}, asked before"; return ← note goal none
        -- Facts that come later can still bound the factors, and `settle` reads all of them again. So before that the search
        -- would mostly be in vain, and what it finds is found then as well.
        if (← get).gathering then
          route.set s!"{← route.get}, later"
          modify fun s => {s with later := s.later.push goal}
          return ← note goal none
        if ← twoWords b form then route.set s!"{← route.get}, both halves"; return ← note goal none
        modify fun s => {s with spent := s.spent.insert form goal}
        Verify.stage "multiplied" <| someProducts a b
    else pure r
  route.set s!"{← route.get}, end {r.isSome}"
  note goal r
where
  note (goal : Expr) (r : Option Expr) : M (Option Expr) := do
    modify fun s => {s with asked := s.asked.insert goal r, failed := if r.isNone then s.failed.insert goal else s.failed}
    return r

end Hence.Core.Tactic
