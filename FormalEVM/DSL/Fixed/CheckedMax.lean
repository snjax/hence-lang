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

/-- The interval of all feasible payouts is exactly [0, q]. The cap matters
on Nat when x = 0, since subtraction saturates. The two products in the
relation are mathematical, even when they would not fit in a word. -/
theorem Checked.div_product_iff {x dx y q : Nat}
    (ok : Checked.div (dx * y) (x + dx) = some q) (r : Nat) :
    (r ≤ y ∧ x * y ≤ (x + dx) * (y - r)) ↔ r ≤ q := by
  obtain ⟨pos, safe, max⟩ := Checked.div_isGreatest ok
  have bound : r ≤ q ↔ (x + dx) * r ≤ dx * y := by
    rw [Nat.mul_comm _ r]
    exact ⟨fun h => Nat.le_trans (Nat.mul_le_mul_right _ h) safe,
      fun h => Nat.le_of_not_gt fun greater => Nat.not_le_of_gt (max r greater) h⟩
  rw [bound, Nat.mul_sub_left_distrib, Nat.add_mul x dx y]
  constructor
  · rintro ⟨cap, h⟩
    have hk := Nat.mul_le_mul_left (x + dx) cap
    rw [Nat.add_mul x dx y] at hk
    omega
  · intro h
    refine ⟨Nat.le_of_mul_le_mul_left (c := x + dx) ?_ pos, by omega⟩
    rw [Nat.add_mul x dx y]
    omega

namespace Fixed
open Lean

/-- Bind the greatest Nat satisfying a product bound or a capped payout
`let dy ← checkedMax (dy ≤ y ∧ (x + dx) * (y - dy) ≥ x * y)`. Both operands of the
division use the same word checks and evaluation order as `checked`. -/
scoped syntax (priority := high) "let " ident " ← " &"checkedMax" "(" term ")" : doElem

private partial def ungroup (t : Term) : Term :=
  match t with
  | `(($x)) => ungroup x
  | _ => t

private def independent (q : Ident) (n d : Term) : MacroM Unit := do
  -- Reject self-reference even when an outer binding has the same name.
  for t in [n, d] do
    if let some use := t.raw.find? (fun s => s.isIdent && q.getId.isPrefixOf s.getId) then
      Macro.throwErrorAt use "the bound variable cannot occur in either operand of division"

private def productFactor (q : Ident) (product n : Term) : MacroM Term := do
  let `($x * $y) := ungroup product
    | Macro.throwErrorAt product "expected a product with the bound variable as one factor"
  let isVar (t : Term) := (ungroup t).raw.isIdent && (ungroup t).raw.getId == q.getId
  let d ← if isVar x then pure y else if isVar y then pure x
          else Macro.throwErrorAt product "expected the bound variable as a factor"
  independent q n d
  return d

-- Recognize the same factors on both sides using scoped syntax equality.
-- Never silently choose one spelling when the two computations differ.
private def productPayout (q : Ident) (cap rel : Term) : MacroM (Term × Term) := do
  let `($v ≤ $y) := ungroup cap
    | Macro.throwErrorAt cap "expected a payout bound q ≤ y"
  let (before, after) ← match ungroup rel with
    | `($a ≤ $b) => pure (a, b)
    | `($b ≥ $a) => pure (a, b)
    | _ => Macro.throwErrorAt rel "expected a non-decreasing product"
  let `($x * $reserve) := ungroup before
    | Macro.throwErrorAt before "expected initial product x * y"
  let `($gain * $loss) := ungroup after
    | Macro.throwErrorAt after "expected final product (x + dx) * (y - q)"
  let `($base + $dx) := ungroup gain
    | Macro.throwErrorAt gain "expected x + dx"
  let `($pool - $out) := ungroup loss
    | Macro.throwErrorAt loss "expected y - q"
  unless ungroup v == (q : Term) && ungroup out == (q : Term) do
    Macro.throwErrorAt out "the payout must be the bound variable"
  unless ungroup x == ungroup base && ungroup reserve == ungroup y && ungroup pool == ungroup y do
    Macro.throwErrorAt rel "inconsistent factors in product constraint"
  let n ← `($dx * $y)
  let d ← `($x + $dx)
  independent q n d
  return (n, d)

macro_rules
  | `(doElem| let $q:ident ← checkedMax ($bound:term)) => do
    let (n, d) ← match ungroup bound with
      | `($cap ∧ $rel) => productPayout q cap rel
      | `($lhs ≤ $n) => pure (n, ← productFactor q lhs n)
      | _ => Macro.throwErrorAt bound "expected a product bound or a capped product constraint"
    `(doElem| let $q:ident ← checked ($n / $d))

/-- Bind the least Nat satisfying a single product bound. Zero divisors fail,
including the degenerate case 0 ≤ q * 0. Both inputs are evaluated once. -/
scoped syntax (priority := high) "let " ident " ← " &"checkedMin" "(" term ")" : doElem

private def operand (k : Ident) (e : Term) : MacroM (TSyntax `doElem) := do
  match ungroup e with
  | `($_:ident) | `($_:num) => `(doElem| let $k:ident : Nat := $e)
  | _ => `(doElem| let $k:ident ← checked ($e))

macro_rules
  | `(doElem| let $q:ident ← checkedMin ($bound:term)) => do
    let `($n ≤ $rhs) := ungroup bound
      | Macro.throwErrorAt bound "expected a product bounded below by ≤"
    let d ← productFactor q rhs n
    let numerator ← operand (← `(ident| numerator)) n
    let denominator ← operand (← `(ident| denominator)) d
    -- The remainder r is strictly below the divisor. This makes r + 1
    -- safe even when n + d - 1 would overflow. The correction is 0 or 1.
    `(doElem| do
      $numerator:doElem
      $denominator:doElem
      let base ← checked (numerator / denominator)
      let $q:ident ← checked (base + (1 - 1 / (numerator - base * denominator + 1))))

end Fixed

open scoped Fixed

/-- Direct specification of the checkedMin expansion on two computed words. -/
def Checked.divUp (n d : Nat) : Option Nat := do
  let q ← checkedMin (n ≤ q * d)
  return q

@[simp] theorem Checked.divUp_zero (n : Nat) : Checked.divUp n 0 = none := by
  simp [divUp, div]

/-- Any two words with a positive divisor admit a checked least quotient,
even if the mathematical product of the answer and divisor exceeds 256 bits. -/
theorem Checked.divUp_least {n d : Nat} (hn : n < 2^256) (hd : d < 2^256) (pos : 0 < d) :
    ∃ q, Checked.divUp n d = some q ∧ n ≤ q * d ∧ ∀ r, r < q → r * d < n := by
  have prod := Nat.div_mul_le_self n d
  have small := Nat.mod_lt n pos
  have size : n % d + 1 < 2^256 := Nat.lt_of_le_of_lt small hd
  simp only [divUp, div, ite_eq_right (Nat.ne_of_gt pos), Option.bind_eq_bind, Option.bind_some,
    mul, ite_eq_left (Nat.lt_of_le_of_lt prod hn), sub, ite_eq_left prod, ← Nat.mod_eq_sub_div_mul,
    add, ite_eq_left size, ite_eq_right (Nat.succ_ne_zero _)]
  by_cases h : n % d = 0
  · have exactDiv := Nat.mod_add_div n d
    rw [h, Nat.zero_add, Nat.mul_comm] at exactDiv
    refine ⟨n / d, ?_, Nat.le_of_eq exactDiv.symm, fun r hr => ?_⟩
    · simp [h, Nat.lt_of_le_of_lt (Nat.div_le_self n d) hn]
    · exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hr pos) exactDiv
  · have rpos := Nat.pos_of_ne_zero h
    have less := Nat.div_lt_self (Nat.lt_of_lt_of_le rpos (Nat.mod_le ..))
      (Nat.lt_of_le_of_lt rpos small)
    have cover := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n / d))
    refine ⟨n / d + 1, ?_, Nat.le_of_lt cover, fun r hr => ?_⟩
    · simp [Nat.div_eq_of_lt (show 1 < n % d + 1 from Nat.succ_lt_succ rpos),
        Nat.lt_of_le_of_lt less hn]
    · rw [Nat.mod_eq_sub_div_mul] at rpos
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.le_of_lt_succ hr))
        (Nat.lt_of_sub_pos rpos)

end FormalEVM.DSL
