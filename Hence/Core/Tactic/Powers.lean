import Hence.Core.Tactic.Derived

/-! Powers with a number as base. An exponent is less than its power, so a counter of halvings is less than what is halved.
And two powers may have neighbours as exponents. A loop that halves the way between two ends keeps
`high = low + 2^(k-i)`, and the next round has `2^(k-(1+i))` there, which is half of it as long as `i < k`. -/
namespace Hence.Core.Tactic
open Lean Meta

theorem power_next {b m n : Nat} (h : m = n+1) : b^m = b*b^n := by rw [h,Nat.pow_succ,Nat.mul_comm]

theorem exponent_less (b n : Nat) (h : Nat.ble 2 b = true) : n < b^n := Nat.lt_pow_self (Nat.le_of_ble_eq_true h)

/-- `n < b^n` for the powers in `types`, which are the statements of `facts`, and `b^m = b*b^n` for two of them with
`m = n+1` by linear arithmetic. The base is a number. -/
def neighbours (facts types : Array Expr) : M (Array Expr) := do
  let open_ (e : Expr) : Bool := (bin? e ``HPow.hPow).any fun (b,n) => (lit? b).any (1 < ·) && (lit? n).isNone
  let powers := (types.foldl (fun acc t => heads open_ t acc) ({} : ExprSet)).toArray
  if 12 < powers.size then return #[]
  let mut out := #[]
  for x in powers do
    if let some (b,n) := bin? x ``HPow.hPow then
      out := out.push (mkApp3 (mkConst ``exponent_less) b n (← mkEqRefl (mkConst ``true)))
  for x in powers do
    for y in powers do
      let (some (b,m),some (c,n)) := (bin? x ``HPow.hPow,bin? y ``HPow.hPow) | continue
      unless b == c && m != n do continue
      let goal := mkNatEq m (mkNatAdd n (mkNatLit 1))
      if ← falsified goal then continue
      if let some h ← omega? facts.toList goal then out := out.push (mkApp4 (mkConst ``power_next) b m n h)
  return out

end Hence.Core.Tactic
