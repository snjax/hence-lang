import Hence.Core.Tactic.Compare

/-!
Two comparisons that are the same one after their terms are moved.

A specification compares `x^4 + 3*A*q*x` with `(3*A*s + x)*q`, and the code `x*(x^3 + q*(3*A-1))` with `3*A*q*s`.
No other fact is needed to see that these say the same: both sides of `a+d = c+b` are one polynomial once each
difference `u-v` that is left over is replaced by its terms.
-/
namespace Hence.Core.Tactic
open Lean Meta

namespace Balance
variable {a b c d : Nat}

theorem le_iff (h : a+d = c+b) : a ≤ b ↔ c ≤ d := by omega
theorem lt_iff (h : a+d = c+b) : a < b ↔ c < d := by omega
theorem le_lt_iff (h : a+d = c+1+b) : a ≤ b ↔ c < d := by omega
theorem lt_le_iff (h : a+1+d = c+b) : a < b ↔ c ≤ d := by omega

/-- `X` and `Y` with the difference `u-v` replaced by its terms. -/
theorem apart {X Y M N P Q u v : Nat} (le : v ≤ u) (x : X = M*(u-v)+P) (y : Y = N*(u-v)+Q)
    (h : M*u+N*v+P = N*u+M*v+Q) : X = Y := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [x,y,Nat.add_sub_cancel_left]
  simp only [Nat.mul_add] at h
  omega

/-- Proves `X = Y` for equal polynomials, where a few differences are taken apart. -/
partial def equal (X Y : Expr) (depth : Nat := 4) : M (Option Expr) := do
  let ((p,q),as) ← (do return ((← Mono.reify X).norm,(← Mono.reify Y).norm) : Mono.R _).run #[]
  if p == q then return ← Mono.equal? X Y
  if depth = 0 || p.length + q.length > 60 then return none
  let left := p.filter (!q.contains ·)
  let right := q.filter (!p.contains ·)
  let differs := (left ++ right).map (·.2)
  let has (i : Nat) := differs.countP (·.contains i)
  -- a factor of all that is left over does not matter
  let found := (List.range as.size).filter fun i => (bin? as[i]! ``HSub.hSub).isSome && 0 < has i && has i < differs.length
  for i in found do
    if differs.any fun l => l.count i > 1 then continue
    let some (u,v) := bin? as[i]! ``HSub.hSub | continue
    let some le ← proveLe v u | continue
    let part (p : Mono.P) (own : List (Nat × List Nat)) : Expr × Expr :=
      let mine := own.filter (·.2.contains i)
      (Mono.build as (mine.map fun (k,l) => (k,l.erase i)),Mono.build as (p.filter (!mine.contains ·)))
    let ((M,P),(N,Q)) := (part p left,part q right)
    let some x ← Mono.equal? X (mkNatAdd (mkNatMul M as[i]!) P) | continue
    let some y ← Mono.equal? Y (mkNatAdd (mkNatMul N as[i]!) Q) | continue
    let some h ← equal (mkNatAdd (mkNatAdd (mkNatMul M u) (mkNatMul N v)) P)
      (mkNatAdd (mkNatAdd (mkNatMul N u) (mkNatMul M v)) Q) (depth-1) | continue
    return some (mkAppN (mkConst ``apart) #[X,Y,M,N,P,Q,u,v,le,x,y,h])
  return none

/-- `p ↔ q` for two comparisons that differ only in the places of their terms. -/
def same? (p q : Expr) : M (Option Expr) := do
  let one := mkNatLit 1
  let (rule,(a,b),(c,d),x,y) ← match rel? p ``LE.le, rel? p ``LT.lt, rel? q ``LE.le, rel? q ``LT.lt with
    | some (a,b), _, some (c,d), _ => pure (``le_iff,(a,b),(c,d),mkNatAdd a d,mkNatAdd c b)
    | _, some (a,b), _, some (c,d) => pure (``lt_iff,(a,b),(c,d),mkNatAdd a d,mkNatAdd c b)
    | some (a,b), _, _, some (c,d) => pure (``le_lt_iff,(a,b),(c,d),mkNatAdd a d,mkNatAdd (mkNatAdd c one) b)
    | _, some (a,b), some (c,d), _ => pure (``lt_le_iff,(a,b),(c,d),mkNatAdd (mkNatAdd a one) d,mkNatAdd c b)
    | _, _, _, _ => return none
  return (← equal x y).map fun h => mkAppN (mkConst rule) #[a,b,c,d,h]

theorem and_right {p q r : Prop} (h : p ↔ q) (k : r) : p ↔ r ∧ q := ⟨fun x => ⟨k,h.mp x⟩,fun x => h.mpr x.2⟩
theorem and_left {p q r : Prop} (h : p ↔ q) (k : r) : p ↔ q ∧ r := ⟨fun x => ⟨h.mp x,k⟩,fun x => h.mpr x.1⟩

/-- The same where `q` is one part of a conjunction. The other parts have to hold anyway, and they are the goals
that are left: a condition for the greatest number also says that its differences are none below zero. -/
partial def alike? (p q : Expr) : M (Option (Expr × Array Expr)) := do
  if let some h ← same? p q then return some (h,#[])
  let .app (.app (.const ``And _) a) b := q | return none
  for (part,rest,rule) in [(b,a,``and_right),(a,b,``and_left)] do
    let some (h,open_) ← alike? p part | continue
    let k ← mkFreshExprSyntheticOpaqueMVar rest
    return some (mkAppN (mkConst rule) #[p,part,rest,h,k],open_.push k)
  return none

theorem through {p p' q q' : Prop} (e : p = p') (f : q = q') (h : p' ↔ q') : p ↔ q := e ▸ f ▸ h

/-- `p ↔ q` as they are, or with the products inside of their terms in one order: a quotient of `3*x/8*y` and one of
`y*(x*3/8)` are the same number, and only then one unknown. -/
def matching? (p q : Expr) : M (Option (Expr × Array Expr)) := do
  if let some r ← alike? p q then return some r
  let (e,f) := (← canonical p,← canonical q)
  if e.expr == p && f.expr == q then return none
  let some (h,open_) ← alike? e.expr f.expr | return none
  return some (mkAppN (mkConst ``through) #[p,e.expr,q,f.expr,← e.getProof,← f.getProof,h],open_)

end Balance
end Hence.Core.Tactic
