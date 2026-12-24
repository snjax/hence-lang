import Hence.Core.Tactic.Model

/-! Two numbers under one bound.

A deposit `x` is at most `cap - c - r`, where `r` is what the contract holds already. Then `x + r` is at most
`cap`, but the bounds of `x` and `r` alone give twice as much. In a product of three such sums that is a factor
of eight, and a size that is true looks as if it were too small. -/
namespace Hence.Core.Tactic
open Lean Meta

theorem hi_shared {a r w C : Nat} (h : a ≤ w-r) (p : w ≤ C) (q : r ≤ C) : a+r ≤ C := by omega
theorem hi_shared' {a r w C : Nat} (h : a ≤ w-r) (p : w ≤ C) (q : r ≤ C) : r+a ≤ C := by omega
theorem summand_left {a b r : Nat} (h : r ≤ a) : r ≤ a+b := Nat.le_trans h (Nat.le_add_right a b)
theorem summand_right {a b r : Nat} (h : r ≤ b) : r ≤ a+b := Nat.le_trans h (Nat.le_add_left b a)
theorem minus_part {w s r : Nat} (h : r ≤ s) : w-s ≤ w-r := Nat.sub_le_sub_left h w
theorem minus_more {w s v r : Nat} (h : w ≤ v-r) : w-s ≤ v-r := Nat.le_trans (Nat.sub_le w s) h
theorem minus_both {t u v a b : Nat} (h : t ≤ u-a) (g : u ≤ v-b) : t ≤ v-(a+b) := by omega
theorem minus_both' {t u v a b : Nat} (h : t ≤ u-a) (g : u ≤ v-b) : t ≤ v-(b+a) := by omega

/-- `r ≤ s`, if `r` is a summand of `s`. -/
private partial def part? (s r : Expr) : Option Expr :=
  if s == r then some (mkApp (mkConst ``Nat.le_refl) s)
  else do
    let (a,b) ← bin? s ``HAdd.hAdd
    (part? a r).map (mkAppN (mkConst ``summand_left) #[a,b,r,·]) <|>
      (part? b r).map (mkAppN (mkConst ``summand_right) #[a,b,r,·])

/-- A `w` with `t ≤ w-r`, if `t` is a difference that takes away `r` among others. -/
partial def takes? (t r : Expr) : Option (Expr × Expr) := do
  let (w,s) ← bin? t ``HSub.hSub
  let one := (part? s r).map fun h => (w,mkAppN (mkConst ``minus_part) #[w,s,r,h])
  let more := (takes? w r).map fun (v,h) => (v,mkAppN (mkConst ``minus_more) #[w,s,v,r,h])
  let both (a b : Expr) (rule : Name) := do
    let (u,h) ← takes? t a
    let (v,g) ← takes? u b
    return (v,mkAppN (mkConst rule) #[t,u,v,a,b,h,g])
  one <|> more <|> do
    let (a,b) ← bin? r ``HAdd.hAdd
    both a b ``minus_both <|> both b a ``minus_both'

end Hence.Core.Tactic
