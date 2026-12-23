import Hence.Core.Tactic.Normal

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

/-- Subterms with a given head. -/
partial def heads (test : Expr → Bool) (e : Expr) (acc : ExprSet := {}) : ExprSet := Id.run do
  if e.hasLooseBVars then return acc
  let acc := if test e then acc.insert e else acc
  match e with
  | .app f a => return heads test a (heads test f acc)
  | .mdata _ a => return heads test a acc
  | _ => return acc

theorem quotient_low (a b : Nat) : a/b*b ≤ a := Nat.div_mul_le_self a b
theorem quotient_high (a b : Nat) (pos : 0 < b) : a+1 ≤ a/b*b+b := div_above a b pos
theorem scaled (c : Nat) {a b : Nat} (h : a ≤ b) : a*c ≤ b*c := Nat.mul_le_mul_right c h
theorem difference (c : Nat) {a b : Nat} (h : b ≤ a) : (a-b+b)*c = a*c := by
  rw [Nat.sub_add_cancel h]
theorem difference' (a b c : Nat) : a*c ≤ (a-b+b)*c := Nat.mul_le_mul_right c (by omega)
theorem remainder (a b : Nat) : a/b*b + a%b = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a b
theorem remainder_lt (a b : Nat) (pos : 0 < b) : a%b+1 ≤ b := Nat.mod_lt a pos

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
    if own.isNone then out := out.push s.facts[i]
  return out

/-- Nonlinear consequences of the facts. A higher level multiplies more comparisons. -/
def consequences (level : Nat) : M (Array Expr) := do
  let mut types := #[]
  for f in ← useful do types := types.push (← inferType f)
  let mut out : Array Expr := #[]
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
      if let some h ← quickLe x b then out := out.push (C ``mul_div_le_right #[x,y,b,h])
      if let some h ← quickLe y b then out := out.push (C ``mul_div_le_left #[x,y,b,h])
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
  while round < 3 do
    let mut fresh := #[]
    for e in queue do
      unless seen.contains e do
        seen := seen.insert e
        let (r,as) ← (Mono.expand? e).run atoms
        atoms := as
        let p ← match r with
          | some (p,_,pf) => out := out.push pf; pure p
          | none =>
            let (r,as) ← (Mono.reify e).run atoms
            atoms := as
            pure r.norm
        fresh := fresh ++ cofactors atoms p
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
        match ← proveLe b a with
        | some h => out := out.push (C ``difference #[c,a,b,h])
        | none => out := out.push (C ``difference' #[a,b,c])
    -- Comparisons of factors.
    if round < level then
      let table ← get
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
            | 1 => known || (quotient && simple)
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
  modify ({· with atoms := atoms})
  return out

/-- A condition inside a flag or a conditional value, without conditions of its own. -/
partial def condition? (e : Expr) : Option Expr := Id.run do
  let isCond (e : Expr) := e.isAppOfArity ``EVM.flag 2 || e.isAppOfArity ``ite 5
  let found := (heads isCond e).toArray.map fun c => if c.isAppOf ``ite then c.getArg! 1 else c.getArg! 0
  return found.find? fun p => (heads isCond p).isEmpty

end Hence.Core.Tactic
