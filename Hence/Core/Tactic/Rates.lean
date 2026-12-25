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
dividend. Where the bound is an unknown, the table of comparisons has it already. -/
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
  for (a,b,s,h) in sums do
    let (r,as) ← (Mono.reify s).run atoms
    atoms := as
    let own := (r.norm.map (·.2)).filter (!·.isEmpty)
    let mut tried : Array (List Nat) := #[]
    for m in divided do
      for l in own do
        let some c := without m l | continue
        if out.size ≥ 12 || c.isEmpty || tried.contains c then continue
        tried := tried.push c
        if own.countP (fun l => divided.contains (Mono.merge l c)) > 1 then
          out := out.push (mkAppN (mkConst ``Nat.mul_le_mul_right) #[a,b,Mono.monomial atoms c,h])
  return (out,atoms)

end Hence.Core.Tactic
