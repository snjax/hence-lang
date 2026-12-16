import FormalEVM.DSL.Checked

/-! A proven simplification, independent of any stack layout or EVM code.
    Only successful, closed arithmetic reduces. A failed operation remains
    part of the tree even when another operand would discard its result. -/
namespace FormalEVM.DSL.Checked.Expr

private def reduce (b : Bin) (x y : Expr) : Expr :=
  match x,y with
  | .lit l,.lit r =>
    match b.eval l r with
    | some n => .lit n
    | none => .bin b x y
  | _,_ => .bin b x y

def fold : Expr → Expr
  | .bin b x y => reduce b x.fold y.fold
  | .test t x y => .test t x.fold y.fold
  | e => e

private theorem eval_reduce (a : List Nat) (b : Bin) (x y : Expr) :
    (reduce b x y).eval a = (Expr.bin b x y).eval a := by
  cases x <;> cases y <;> try rfl
  simp only [reduce]
  split <;> simp_all [eval]

theorem eval_fold (a : List Nat) (e : Expr) : e.fold.eval a = e.eval a := by
  induction e with
  | arg | lit => rfl
  | bin b x y hx hy | test b x y hx hy =>
    simp only [fold,eval_reduce,eval,hx,hy]

end FormalEVM.DSL.Checked.Expr
