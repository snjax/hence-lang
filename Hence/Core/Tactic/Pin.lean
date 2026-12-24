import Hence.Core.Tactic.Arith

/-! Unknowns with few values left.

A number below three that is neither zero nor one is two. The linear solver knows this for its own
questions, but a table that is read at the unknown needs the equation: `r j` is `r 2`. -/
namespace Hence.Core.Tactic
open Lean Meta

theorem past_least {a k : Nat} (h : k ≤ a) (ne : ¬ a = k) : k+1 ≤ a := Nat.lt_of_le_of_ne h (Ne.symm ne)
theorem before_greatest {a k : Nat} (h : a ≤ k+1) (ne : ¬ a = k+1) : a ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h ne)
theorem strictly_below (a b : Nat) (h : a ≤ b) (ne : ¬ a = b) : a+1 ≤ b := Nat.lt_of_le_of_ne h ne
theorem strictly_above (a b : Nat) (h : b ≤ a) (ne : ¬ a = b) : b+1 ≤ a := Nat.lt_of_le_of_ne h (Ne.symm ne)
theorem from_zero (a : Nat) : 0 ≤ a := Nat.zero_le a
theorem pinned {a k : Nat} (h : k ≤ a) (g : a ≤ k) : a = k := Nat.le_antisymm g h

/-- The best literal among the terms below or above an unknown, as the facts state them. -/
private def ends (a : Expr) : M ((Nat × Expr) × Option (Nat × Expr)) := do
  let s ← get
  let lo := (s.below.getD a #[]).foldl (init := (0,mkApp (mkConst ``from_zero) a)) fun m (e,p) =>
    match lit? e with | some n => if m.1 < n then (n,p) else m | none => m
  let hi := (s.above.getD a #[]).foldl (init := (none : Option (Nat × Expr))) fun m (e,p) =>
    match lit? e with | some n => if m.all (n < ·.1) then some (n,p) else m | none => m
  return (lo,hi)

/-- Moves the ends of an unknown over the values that the facts exclude. The result is its value with a
proof, if only one is left. `order` records a new bound. -/
def pin? (order : Expr → Expr → Expr → M Unit) (a : Expr) : M (Option (Nat × Expr)) := do
  let not := fun (n : Nat) => return match (← get).truths[mkNatEq a (mkNatLit n)]? with
    | some (false,h) => some h
    | _ => (none : Option Expr)
  repeat
    let ((k,p),some (n,q)) ← ends a | return none
    if n < k then return none
    if k = n then return some (k,mkAppN (mkConst ``pinned) #[a,mkNatLit k,p,q])
    if let some h ← not k then
      order (mkNatLit (k+1)) a (mkAppN (mkConst ``past_least) #[a,mkNatLit k,p,h])
    else if let some h ← not n then
      order a (mkNatLit (n-1)) (mkAppN (mkConst ``before_greatest) #[a,mkNatLit (n-1),q,h])
    else return none
  return none

end Hence.Core.Tactic
