import Lean

/-!
`simp` finds that `0` and `10^18 * (n + 1)` are different numbers, but its proof compares their constructors. For that the
kernel writes the product as a successor, one step for each unit of the constant, and such a step keeps its memory. A short
contract that divides by such a product took all of the machine. Here the proof is the sign of sums, products and powers.
-/
namespace Hence.Core.Tactic
open Lean Meta

private theorem literal {n : Nat} (h : Nat.ble 1 n = true) : 0 < n := Nat.le_of_ble_eq_true h

/-- A proof of `0 < e` that follows the operations of `e` and stops at each other term. -/
partial def aboveZero? (e : Expr) : MetaM (Option Expr) := do
  if let some n := e.nat? <|> e.rawNatLit? then
    if n == 0 then return none
    return some <| mkApp2 (.const ``literal []) e (← mkEqRefl (.const ``Bool.true []))
  match e.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd,#[_,_,_,_,a,b]) =>
    if let some h ← aboveZero? b then return some (← mkAppOptM ``Nat.add_pos_right #[b,a,h])
    let some h ← aboveZero? a | return none
    return some (← mkAppM ``Nat.add_pos_left #[h,b])
  | (``HMul.hMul,#[_,_,_,_,a,b]) =>
    let some h ← aboveZero? a | return none
    let some k ← aboveZero? b | return none
    return some (← mkAppM ``Nat.mul_pos #[h,k])
  | (``HPow.hPow,#[_,_,_,_,a,n]) =>
    let some h ← aboveZero? a | return none
    return some (← mkAppOptM ``Nat.pow_pos #[a,n,h])
  | (``Nat.succ,#[a]) => return some (mkApp (.const ``Nat.succ_pos []) a)
  | _ => return none

private theorem zero_eq {a : Nat} (h : 0 < a) : (0 = a) = False := eq_false (Nat.ne_of_lt h)
private theorem eq_zero {a : Nat} (h : 0 < a) : (a = 0) = False := eq_false (Nat.ne_of_gt h)

private def zero (e : Expr) : Bool := (e.nat? <|> e.rawNatLit?) == some 0

/-- Two different constructors are not equal. For numbers this is a sign, see above, and never the kernel's own comparison. -/
simproc_decl distinct (_ = _) := fun e => do
  let_expr Eq t a b ← e | return .continue
  unless t.isConstOf ``Nat do return ← reduceCtorEq e
  if zero a then if let some h ← aboveZero? b then return .done {expr := .const ``False [], proof? := mkApp2 (.const ``zero_eq []) b h}
  if zero b then if let some h ← aboveZero? a then return .done {expr := .const ``False [], proof? := mkApp2 (.const ``eq_zero []) a h}
  return .continue

/-- The simplification procedures of Lean, with `distinct` for constructors. -/
def simprocs : CoreM Simprocs := do ((← Simp.getSimprocs).erase ``reduceCtorEq).add ``distinct true

end Hence.Core.Tactic
