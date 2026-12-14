import FormalEVM.DSL.Ledger.Expression

/- A rate is computed with Nat. No divisibility assumption is needed.
   The issue bound applies to the gross amount after the balance check. -/
namespace FormalEVM.DSL.Ledger

inductive Portion
  | amount
  | fraction (base : Portion) (numerator : Option Nat) (denominator : Nat)
  | rest (part : Portion)
  deriving Repr, DecidableEq

namespace Portion

def expr : Portion → Expr
  | .amount => .arg 2
  | .fraction x (some k) d => .div (.mul x.expr (.lit k)) (.lit d)
  | .fraction x none d => .div x.expr (.lit d)
  | .rest x => .sub (.arg 2) x.expr

def read : Expr → Option Portion
  | .arg 2 => some .amount
  | .div (.mul a (.lit k)) (.lit d) => return .fraction (← read a) (some k) d
  | .div a (.lit d) => return .fraction (← read a) none d
  | .sub (.arg 2) a => return .rest (← read a)
  | _ => none

def value (n : Nat) : Portion → Nat
  | .amount => n
  | .fraction x k d => x.value n * k.getD 1 / d
  | .rest x => n - x.value n

def safe (g : Nat) : Portion → Bool
  | .amount => true
  | .fraction x k d => x.safe g &&
      decide (0 < d ∧ d < 2^256 ∧ k.getD 1 ≤ d ∧ g * k.getD 1 < 2^256)
  | .rest x => x.safe g

variable {t : Portion} {g n : Nat}

theorem bound (h : t.safe g = true) (n : Nat) : t.value n ≤ n := by
  induction t with
  | amount => exact Nat.le_refl _
  | rest x => exact Nat.sub_le _ _
  | fraction x k d ih =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [value]
    exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul (ih h.1) h.2.2.2.1))
      (Nat.le_of_eq (Nat.mul_div_cancel n h.2.1))

theorem eval (h : t.safe g = true) (s : State) (sender a b n : Nat) (static : Bool) :
    t.expr.eval {read := s, sender, args := [a,b,n], static} = some (t.value n) := by
  induction t with
  | amount => rfl
  | rest x ih =>
    have small := bound (t := x) (g := g) h n
    simp [expr,Expr.eval,ih h,value,small]
  | fraction x k d ih =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at h
    have nz := Nat.ne_of_gt h.2.1
    cases k <;> simp [expr,Expr.eval,ih h.1,value,nz]

def method (t : Portion) : Method :=
  let n := Expr.arg 2
  let fee := t.expr
  let net := Expr.sub n fee
  {name := "", inputs := [.address,.address,.uint], output := .bool, mutability := .nonpayable,
   body := [⟨[],.check .sender⟩,
     ⟨[],.require (.le n (.field "units" .sender)) none⟩,
     ⟨[],.check fee⟩,⟨[],.check net⟩,
     ⟨[],.write (.field "units" .sender) (.debit n)⟩,
     ⟨[],.write (.field "units" (.arg 0)) (.credit net)⟩,
     ⟨[],.write (.field "units" (.arg 1)) (.credit fee)⟩,
     LP.log "Transfer" .sender (.arg 0) net,
     LP.log "Transfer" .sender (.arg 1) fee],
   result := .boolean true}

end Portion
end FormalEVM.DSL.Ledger
