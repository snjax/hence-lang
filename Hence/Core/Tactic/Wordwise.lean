import Hence.Core.Tactic.Normal

/-!
Products of numbers in several words.

The code multiplies two numbers of two words each and tests the upper words of the result. All it computes are the
products of the words. The specification names the product of the numbers. Both are linear in the products of the words
once each number stands as `2^256 * upper + lower` below its cofactors, and then a linear solver finds the carries.
-/
namespace Hence.Core.Tactic
open Lean Meta

private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as

/-- A number from its words. The upper word may have any form, such as a part of a quotient. -/
theorem from_words {X q m : Nat} (h : q = X/m) : q*m + X%m = X := by rw [h]; exact remainder X m

/-- `X*c = (q*m + X%m)*c` for the numbers `X` whose words `q = X/m` and `X%m` are both multiplied with something, and
for each such cofactor `c`. A product of two numbers needs the equation of the second one below each word of the first,
so the new products count as well. -/
def byWords : M (Array Expr) := do
  let types ← (← useful).mapM fun f => do instantiateMVars (← inferType f)
  let mut atoms := (← get).atoms
  -- the products as lists of their factors
  let mut monos : Array (List Nat) := #[]
  let read (e : Expr) (atoms : Array Expr) : MetaM (List (List Nat) × Array Expr) := do
    let (r,as) ← (Mono.expand? e).run atoms
    if let some (p,_,_) := r then return (p.map (·.2),as)
    let (r,as) ← (Mono.reify e).run atoms
    return (r.norm.map (·.2),as)
  for t in types do
    for e in (products t).toArray do
      let (ls,as) ← read e atoms
      atoms := as
      for l in ls do if l.length > 1 && !monos.contains l then monos := monos.push l
  -- the numbers with the places of their words among the atoms
  let mut numbers : Array (Expr × Nat × Nat × Expr) := #[]
  let factors := monos.foldl (fun (acc : Array Nat) l => l.foldl (fun acc i => if acc.contains i then acc else acc.push i) acc) #[]
  for r in factors do
    let some (X,m) := bin? atoms[r]! ``HMod.hMod | continue
    unless (lit? m).any (1 < ·) do continue
    for q in factors do
      if (bin? atoms[q]! ``HDiv.hDiv).isNone then continue
      let some h ← isPart? atoms[q]! X m | continue
      numbers := numbers.push (X,q,r,C ``from_words #[X,atoms[q]!,m,h])
  if numbers.isEmpty then return #[]
  let mut out := #[]
  let mut done : ExprSet := {}
  for _ in [0:3] do
    let known := monos
    for (X,q,r,h) in numbers do
      for l in known do
        for i in [q,r] do
          unless l.contains i do continue
          let c := Mono.monomial atoms (l.erase i)
          let e := mkNatMul X c
          if done.contains e || out.size ≥ 24 then continue
          done := done.insert e
          let some (_,sum,_) := (← inferType h).eq? | continue
          out := out.push (C ``scaled_eq #[c,sum,X,h])
          for e in [mkNatMul sum c,e] do
            let (ls,as) ← read e atoms
            atoms := as
            for l in ls do if l.length > 1 && !monos.contains l then monos := monos.push l
    if monos.size = known.size then break
  modify ({· with atoms := atoms})
  for l in monos do
    let m := Mono.monomial atoms l
    if let some (_,p) ← hi m then out := out.push p
  return out

end Hence.Core.Tactic
