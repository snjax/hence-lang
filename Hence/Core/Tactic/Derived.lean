import Hence.Core.Tactic.Canonical

/-!
Comparisons for products. A product is bounded by comparing its factors, and the table only knows
the comparisons that were stated. Here the linear solver derives others from all facts together,
before anything is multiplied.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- `a ≤ b` from the table, or else from all facts. Concrete values rule out most false questions. -/
def derivedLe (a b : Expr) : M (Option Expr) := do
  if let some p ← quickLe a b then return some p
  let goal := mkNatLE a b
  if let some r := (← get).asked[goal]? then return r
  if ← falsified goal then return none
  let r ← linear goal
  modify fun s => {s with asked := s.asked.insert goal r}
  return r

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
