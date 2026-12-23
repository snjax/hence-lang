import Hence.Core.Tactic.Normal
import Hence.Core.Tactic.Monomial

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

namespace Mono

def E.quote : E → Expr
  | .num n => mkApp (mkConst ``E.num) (mkRawNatLit n)
  | .atom i => mkApp (mkConst ``E.atom) (mkRawNatLit i)
  | .add a b => mkApp2 (mkConst ``E.add) a.quote b.quote
  | .mul a b => mkApp2 (mkConst ``E.mul) a.quote b.quote
  | .pow a n => mkApp2 (mkConst ``E.pow) a.quote (mkRawNatLit n)

private def listOf (t : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) t a r) (mkApp (mkConst ``List.nil [0]) t)

def quoteP (p : P) : Expr :=
  let nat := mkConst ``Nat
  let line := mkApp (mkConst ``List [0]) nat
  listOf (mkApp2 (mkConst ``Prod [0,0]) nat line) (p.map fun (c,l) =>
    mkApp4 (mkConst ``Prod.mk [0,0]) nat line (mkRawNatLit c) (listOf nat (l.map mkRawNatLit)))

abbrev R := StateT (Array Expr) MetaM

def index (e : Expr) : R Nat := do
  match (← get).findIdx? (· == e) with
  | some i => return i
  | none => modify (·.push e); return (← get).size-1

partial def reify (e : Expr) : R E := do
  if let some n := lit? e then return .num n
  if let some (a,b) := bin? e ``HAdd.hAdd then return .add (← reify a) (← reify b)
  if let some (a,b) := bin? e ``HMul.hMul then return .mul (← reify a) (← reify b)
  if let some (a,n) := bin? e ``HPow.hPow then
    if let some n := lit? n then if n ≤ 16 then return .pow (← reify a) n
  return .atom (← index e)

def monomial (as : Array Expr) (l : List Nat) : Expr :=
  match l.reverse with
  | [] => L 1
  | i :: r => r.foldl (fun acc j => mkNatMul as[j]! acc) as[i]!

def build (as : Array Expr) : P → Expr
  | [] => L 0
  | p => match (p.map one).reverse with
    | [] => L 0
    | t :: r => r.foldl (fun acc u => mkNatAdd u acc) t
where one : Nat × List Nat → Expr
  | (c,[]) => L c
  | (c,l) => if c = 1 then monomial as l else mkNatMul (L c) (monomial as l)

def quoteAtoms (as : Array Expr) : Expr := listOf (mkConst ``Nat) as.toList

/-- The sum of monomials equal to `e`, with a proof. The atoms are shared between calls. -/
def expand? (e : Expr) : R (Option (P × Expr × Expr)) := do
  let r ← reify e
  let p := r.norm
  if p.length > 200 then return none
  let as ← get
  let e' := build as p
  if e' == e then return none
  let pf := mkAppN (mkConst ``Mono.expand) #[quoteAtoms as,r.quote,quoteP p,
    mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr P) (quoteP p)]
  return some (p,e',← mkExpectedTypeHint pf (mkNatEq e e'))
where
  toTypeExpr (_ : Type) : Expr :=
    mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat)
      (mkApp (mkConst ``List [0]) (mkConst ``Nat)))

end Mono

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

/-- Nonlinear consequences of the facts. A higher level multiplies more comparisons. -/
def consequences (level : Nat) : M (Array Expr) := do
  let mut types := #[]
  for f in (← get).facts do types := types.push (← inferType f)
  let mut out : Array Expr := #[]
  let mut atoms : Array Expr := #[]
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
  return out

/-- A condition inside a flag or a conditional value, without conditions of its own. -/
partial def condition? (e : Expr) : Option Expr := Id.run do
  let isCond (e : Expr) := e.isAppOfArity ``EVM.flag 2 || e.isAppOfArity ``ite 5
  let found := (heads isCond e).toArray.map fun c => if c.isAppOf ``ite then c.getArg! 1 else c.getArg! 0
  return found.find? fun p => (heads isCond p).isEmpty

/-- Rewrites every polynomial inside a term to its sum of monomials. -/
def canonical (e : Expr) : MetaM Simp.Result := do
  let atoms ← IO.mkRef #[]
  let ctx ← Simp.mkContext {} #[] {}
  let post (e : Expr) : SimpM Simp.Step := do
    unless (bin? e ``HMul.hMul).isSome || (bin? e ``HAdd.hAdd).isSome || (bin? e ``HPow.hPow).isSome do
      return .done {expr := e}
    if e.hasLooseBVars then return .done {expr := e}
    let (r,as) ← (Mono.expand? e).run (← atoms.get)
    atoms.set as
    match r with
    | some (_,e',pf) => return .done {expr := e', proof? := pf}
    | none => return .done {expr := e}
  return (← Simp.main e ctx {} {post}).1

end Hence.Core.Tactic
