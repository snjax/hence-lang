import Hence.DSL.Checked.Scale
import Lean.Elab.Deriving.ToExpr

namespace Hence.DSL.Checked

deriving instance Lean.ToExpr for Bin
deriving instance Lean.ToExpr for Test
deriving instance Lean.ToExpr for Expr

namespace Adjustment

-- Use a scalar in checked models. This avoids pulling the unused panic
-- branch of the generic list access instance into the Fixed import audit.
def apply (input : Nat) : Expr → Option Nat
  | .arg i => if i = 0 then some input else none
  | .lit n => some n
  | .bin op x y => do op.eval (← apply input x) (← apply input y)
  | .test op x y => do return op.eval (← apply input x) (← apply input y)

theorem singleton (x : Nat) (e : Expr) : apply x e = e.eval [x] := by
  induction e with
  | arg i => cases i <;> simp [apply,Expr.eval]
  | lit => rfl
  | bin op a b ha hb | test op a b ha hb => simp only [apply,Expr.eval,ha,hb]

/-- Require an explicit debit from the input. Only checked expressions
    with positive constant denominators can determine the deduction. -/
def arithmetic : Expr → Bool
  | .arg i => i == 0
  | .lit _ => true
  | .bin .div a (.lit d) => d > 0 && arithmetic a
  | .bin .div .. | .test .. => false
  | .bin _ a b => arithmetic a && arithmetic b

def bounded : Expr → Bool
  | .arg 0 => true
  | .bin .sub (.arg 0) deduction => arithmetic deduction
  | _ => false

def select (decl : Except String Expr) : Except String Expr := do
  let e := (← decl).fold
  unless bounded e do
    throw "expected the input or the input minus a checked deduction with positive constant divisors"
  return e

theorem respects (e : Expr) (good : bounded e = true) (x y : Nat)
    (paid : e.eval [x] = some y) : y ≤ x := by
  unfold bounded at good
  split at good
  · simp [Expr.eval] at paid
    exact Nat.le_of_eq paid.symm
  · simp [Expr.eval, Bin.eval, Option.bind_eq_some_iff] at paid
    obtain ⟨n,_,h⟩ := paid
    unfold sub at h
    split at h <;> simp_all <;> omega
  · contradiction

/-- The proposed expression must agree with source evaluation, including
    undefined intermediates. A successful result cannot exceed the input. -/
def Realizes (decl : Except String Expr) (f : Nat → Option Nat) : Prop :=
  ∃ e, decl.toOption = some e ∧ (∀ x, f x = e.eval [x]) ∧ ∀ x y, f x = some y → y ≤ x

theorem realizes {decl : Except String Expr} (e : Expr)
    (ok : decl.toOption.map Expr.fold = some e ∧ bounded e = true) :
    Realizes decl (fun x => apply x e) := by
  simp only [singleton]
  obtain ⟨source,parsed,folded⟩ := Option.map_eq_some_iff.mp ok.1
  refine ⟨source,parsed,fun x => ?_,respects e ok.2⟩
  subst e
  exact Expr.eval_fold [x] source

end Adjustment
end Hence.DSL.Checked
