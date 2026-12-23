import Hence.Core.Tactic.Nonlinear

/-!
Comparison of the parts of a number in limbs with the number.

The high part of a sum is at least the sum of the high parts, and that of a product at least the
product with a high part. Code that adds up the parts of a long number tests for a carry there, and
a carry that this excludes must not become a case of its own.
-/
namespace Hence.Core.Tactic
open Lean Meta

private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

theorem lift_high (R m : Nat) : R/m*m ≤ R := Nat.div_mul_le_self R m
theorem lift_add {m a b c d : Nat} (h : a*m ≤ c) (g : b*m ≤ d) : (a+b)*m ≤ c+d := by
  rw [Nat.add_mul]; exact Nat.add_le_add h g
theorem lift_left {m b d : Nat} (a : Nat) (h : b*m ≤ d) : a*b*m ≤ a*d := by
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left a h
theorem lift_right {m a c : Nat} (b : Nat) (h : a*m ≤ c) : a*b*m ≤ c*b := by
  rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right b h
theorem le_high {m a c N : Nat} (pos : 0 < m) (h : a*m ≤ c) (g : c ≤ N) : a ≤ N/m :=
  (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans h g)
theorem le_of_part {N r c : Nat} (h : N = r+c) : c ≤ N := h ▸ Nat.le_add_left c r

/-- A bound of `a*m` in which every `R/m` of `a` has become `R`, if there is one. -/
private partial def lifted (a m : Expr) : Option (Expr × Expr) := do
  if let some (R,k) := bin? a ``HDiv.hDiv then
    guard (k == m)
    return (R,C ``lift_high #[R,m])
  if let some (x,y) := bin? a ``HAdd.hAdd then
    if (lifted x m).isNone && (lifted y m).isNone then none
    let part (e : Expr) := (lifted e m).getD (mkNatMul e m,C ``Nat.le_refl #[mkNatMul e m])
    let ((c,h),(d,g)) := (part x,part y)
    return (mkNatAdd c d,C ``lift_add #[m,x,y,c,d,h,g])
  if let some (x,y) := bin? a ``HMul.hMul then
    if let some (d,h) := lifted y m then return (mkNatMul x d,C ``lift_left #[m,y,d,x,h])
    if let some (c,h) := lifted x m then return (mkNatMul c y,C ``lift_right #[m,x,c,y,h])
  none

/-- `a ≤ N/m` when `a` is made of the high parts of numbers that `N` contains. -/
def partsLe (a b : Expr) : M (Option Expr) := do
  let some (N,m) := bin? b ``HDiv.hDiv | return none
  unless (lit? m).any (0 < ·) do return none
  let some (c,h) := lifted a m | return none
  let some g ← (do
    if let some h ← Mono.equal? c N then return some (C ``Nat.le_of_eq #[c,N,h])
    let some r ← Mono.minus? N c | return none
    let some h ← Mono.equal? N (mkNatAdd r c) | return none
    return some (C ``le_of_part #[N,r,c,h]) : MetaM (Option Expr)) | return none
  return some (C ``le_high #[m,a,c,N,C ``lit_lt #[L 0,m,yes],h,g])

end Hence.Core.Tactic
