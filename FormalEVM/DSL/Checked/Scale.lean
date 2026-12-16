import FormalEVM.DSL.Checked.Source
import Lean.Elab.BuiltinTerm

/-! A checked, internal scaling rule in an imported contract. The parser
    preserves both operands even when their ratio could be simplified.
    A different multiplier can change which arguments overflow. -/
namespace FormalEVM.DSL.Checked

structure Scale where
  numerator : Nat
  denominator : Nat
  deriving DecidableEq, Repr

def Scale.parse (raw : List Nat) (model rule : String) : Except String Scale := do
  let (name,ts) ← BinarySource.header raw
  unless name = model do throw s!"expected contract {model}"
  let "checked"::fn::"("::x::":"::"Nat"::")"::"="::tokens := ts
      | throw s!"expected checked {rule}(fee: Nat) = expression"
  unless fn = rule && BinarySource.identifier x && x != "checked" do
    throw s!"expected the internal rule {rule} with one argument"
  let (.bin .div (.bin .mul (.arg 0) (.lit n)) (.lit d),["}"]) ← expression [x] tokens
      | throw "expected an argument multiplied and divided by decimal constants"
  unless d > 0 do throw "expected a positive denominator"
  return ⟨n,d⟩

def Scale.eval (s : Scale) (x : Nat) : Option Nat := do
  div (← mul x s.numerator) s.denominator

/-- Bind the exact text to the rule used by all endpoints, including
    failure at the intermediate multiplication. -/
def Scale.Realizes (raw : List Nat) (model rule : String) (f : Nat → Option Nat) : Prop :=
  ∃ s, (parse raw model rule).toOption = some s ∧ ∀ x, f x = s.eval x

open Lean in
/-- Proposal only. The delivery proves Realizes again from the original bytes. -/
def Scale.quote (source model rule : String) (mulDiv : Name) : Elab.Term.TermElabM Lean.Expr := do
  match parse (source.toUTF8.data.toList.map UInt8.toNat) model rule with
  | .error e => throwError "{e}"
  | .ok s =>
    return mkLambda `x .default (mkConst ``Nat)
      (mkApp3 (mkConst mulDiv) (mkBVar 0) (toExpr s.numerator) (toExpr s.denominator))

end FormalEVM.DSL.Checked
