import Hence.Core.Tactic.Derived

/-!
The parts of an amount. A fee is divided by rates whose sum has a number as its bound, and each part is rounded down:
`f*a/10000 + f*b/10000 ≤ f` for `a + b ≤ 10000`. The linear solver knows the quotients, but not that `f*a + f*b ≤ f*10000`.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- `m` without the factors of `l`, if it has them all. -/
def without (m l : List Nat) : Option (List Nat) :=
  l.foldl (fun r i => r.bind fun r => if r.contains i then some (r.erase i) else none) (some m)

/-- A sum with a number as its bound, from above or from below, times a factor with which two of its terms stand in a
dividend. Where the bound is an unknown, the table of comparisons has it already. A rate can also stand there for the
term that is its bound: `f*a/10000 + f*r/10000 ≤ f` for `a + b ≤ 10000` and `r ≤ b`. -/
def boundedSums (facts : Array (Expr × Expr)) (quots atoms : Array Expr) : M (Array Expr × Array Expr) := do
  let mut atoms := atoms
  let mut out := #[]
  let mut sums := #[]
  for (t,h) in facts do
    let next (a : Expr) := match lit? a with | some n => mkNatLit (n+1) | none => mkNatAdd a (mkNatLit 1)
    let some (a,b) := rel? t ``LE.le <|> (rel? t ``LT.lt).map fun (a,b) => (next a,b) | continue
    let some (s,K) := ((lit? b).map (a,·)) <|> ((lit? a).map (b,·)) | continue
    -- that a sum fits into a word, or is not zero, says nothing about its parts
    if 1 < K && K < 2^255 && (bin? s ``HAdd.hAdd).isSome then sums := sums.push (a,b,s,h)
  if sums.isEmpty then return (out,atoms)
  let mut divided : Array (List Nat) := #[]
  for q in quots do
    let some (a,d) := bin? q ``HDiv.hDiv | continue
    if (lit? d).isNone then continue
    let (r,as) ← (Mono.reify a).run atoms
    atoms := as
    for (_,l) in r.norm do if l.length > 1 && !divided.contains l then divided := divided.push l
  if divided.size < 2 then return (out,atoms)
  let {above,below,..} ← get
  for (a,b,s,h) in sums do
    let (r,as) ← (Mono.reify s).run atoms
    atoms := as
    let up := (lit? b).isSome
    let table := if up then below else above
    -- Each term of the sum in the ways in which it can stand in a dividend: itself, or a rate that has it as its bound.
    let mut own : Array (Array (List Nat × Option (Expr × Expr × Expr))) := #[]
    for (_,l) in r.norm do
      if l.isEmpty then continue
      let mut ways := #[(l,none)]
      if let [i] := l then
        let e := atoms[i]!
        for (x,pf) in table.getD e #[] do
          if ways.size ≥ 4 || (lit? x).isSome then continue
          let (r,as) ← (Mono.reify x).run atoms
          atoms := as
          if let [(1,l)] := r.norm then
            unless l.isEmpty do ways := ways.push (l,some (if up then (x,e,pf) else (e,x,pf)))
      own := own.push ways
    let mut tried : Array (List Nat) := #[]
    for m in divided do
      for (l,_) in own.flatten do
        let some c := without m l | continue
        if out.size ≥ 12 || c.isEmpty || tried.contains c then continue
        tried := tried.push c
        let used := own.filterMap fun ways => ways.find? fun (l,_) => divided.contains (Mono.merge l c)
        if used.size > 1 then
          let times (a b h : Expr) := mkAppN (mkConst ``Nat.mul_le_mul_right) #[a,b,Mono.monomial atoms c,h]
          out := out.push (times a b h) ++ used.filterMap fun (_,way) => way.map fun (a,b,h) => times a b h
  return (out,atoms)

end Hence.Core.Tactic
