import Hence.Core.Tactic.Arith
import Hence.Core.Tactic.Monomial

/-! Sums of monomials for expressions. The order of the atoms is part of the state, so equal
polynomials always get the same form. -/
namespace Hence.Core.Tactic
open Lean Meta

private def L (n : Nat) : Expr := mkNatLit n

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

/-- Rewrites the polynomials inside a term to sums of monomials, from the inside out. -/
def canonical (e : Expr) : M Simp.Result := fun ref => do
  let ctx ← Simp.mkContext {} #[] {}
  let post (e : Expr) : SimpM Simp.Step := do
    unless (bin? e ``HMul.hMul).isSome || (bin? e ``HAdd.hAdd).isSome || (bin? e ``HPow.hPow).isSome do
      return .done {expr := e}
    if e.hasLooseBVars then return .done {expr := e}
    let (r,as) ← (Mono.expand? e).run (← ref.get).atoms
    ref.modify ({· with atoms := as})
    match r with
    | some (_,e',pf) => return .done {expr := e', proof? := pf}
    | none => return .done {expr := e}
  return (← Simp.main e ctx {} {post}).1

theorem same_sub {a b c d : Nat} (h : a = c) (g : b = d) : a-b = c-d := by rw [h,g]

/-- A dividend or divisor in canonical form. A product by a sum over a literal stays a product,
because its factors say more about the quotient than its expansion does. -/
partial def ordered (e : Expr) (literal : Bool) : M (Option (Expr × Expr)) := do
  if let some (a,b) := bin? e ``HSub.hSub then
    let p ← ordered a false
    let q ← ordered b false
    if p.isNone && q.isNone then return none
    let (a',p) ← match p with | some r => pure r | none => pure (a,← mkEqRefl a)
    let (b',q) ← match q with | some r => pure r | none => pure (b,← mkEqRefl b)
    return some (mkNatSub a' b',mkAppN (mkConst ``same_sub) #[a,b,a',b',p,q])
  let product (e : Expr) : Bool := (e.find? fun t => match bin? t ``HMul.hMul with
    | some (a,b) => (lit? a).isNone && (lit? b).isNone
    | none => (bin? t ``HPow.hPow).isSome).isSome
  let sum := (bin? e ``HAdd.hAdd).isSome || (bin? e ``HMul.hMul).isSome
  unless sum do return none
  let factored := literal && match bin? e ``HMul.hMul with
    | some (a,b) => (bin? a ``HAdd.hAdd).isSome || (bin? b ``HAdd.hAdd).isSome
    | none => false
  if factored || (literal && !product e) then return none
  let s ← get
  let (r,as) ← (Mono.expand? e).run s.atoms
  set {s with atoms := as}
  return r.map fun (_,e',pf) => (e',pf)

end Hence.Core.Tactic
