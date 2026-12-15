import FormalEVM.DSL.Fixed.CheckedMath

namespace FormalEVM.DSL

/-- On success the quotient satisfies the relation and every greater Nat
violates it. A zero denominator has no greatest solution and fails. -/
theorem Checked.div_isGreatest {n d q : Nat} (ok : Checked.div n d = some q) :
    0 < d ∧ q * d ≤ n ∧ ∀ r, q < r → n < r * d := by
  unfold Checked.div at ok
  split at ok
  · contradiction
  · rename_i hd
    cases ok
    have pos := Nat.pos_of_ne_zero hd
    exact ⟨pos, (Nat.le_div_iff_mul_le pos).mp (Nat.le_refl _), fun _ hr =>
      Nat.not_le.mp fun h => Nat.not_le_of_gt hr ((Nat.le_div_iff_mul_le pos).mpr h)⟩

namespace Fixed
open Lean

/-- Bind the greatest Nat satisfying one product bound, for example
`let dy ← checkedMax (dy * (x + dx) ≤ dx * y)`. Both operands of the
division use the same word checks and evaluation order as `checked`. -/
scoped syntax (priority := high) "let " ident " ← " &"checkedMax" "(" term ")" : doElem

private partial def ungroup (t : Term) : Term :=
  match t with
  | `(($x)) => ungroup x
  | _ => t

private def maxOperands (q : Ident) (bound : Term) : MacroM (Term × Term) := do
  let `($lhs ≤ $n) := ungroup bound
    | Macro.throwErrorAt bound "expected a product bounded above by ≤"
  let `($x * $y) := ungroup lhs
    | Macro.throwErrorAt lhs "expected a product with the bound variable as one factor"
  let isVar (t : Term) := (ungroup t).raw.isIdent && (ungroup t).raw.getId == q.getId
  let d ← if isVar x then pure y else if isVar y then pure x
          else Macro.throwErrorAt lhs "expected the bound variable as a factor"
  -- Reject self-reference even when an outer binding has the same name.
  for t in [n, d] do
    if let some use := t.raw.find? (fun s => s.isIdent && q.getId.isPrefixOf s.getId) then
      Macro.throwErrorAt use "the bound variable cannot occur in either operand of division"
  return (n, d)

macro_rules
  | `(doElem| let $q:ident ← checkedMax ($bound:term)) => do
    let (n, d) ← maxOperands q bound
    `(doElem| let $q:ident ← checked ($n / $d))

end Fixed
end FormalEVM.DSL
