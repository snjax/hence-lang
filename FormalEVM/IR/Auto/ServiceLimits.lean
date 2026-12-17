import FormalEVM.Token.Address
import FormalEVM.DSL.Service.Semantics

/-! Literal and ABI-indexed price bounds with the same semantics in LP operations and
    multi-hop trades. Both prices may be derived from external replies. -/
namespace FormalEVM.IR.Auto.ServiceLimits
open EVM
open FormalEVM.Token (arg)

/-- Compare a computed price with an ABI argument or a literal. Literal
    constraints use index zero for the existing nonempty argument scope. -/
structure Bound where
  second : Bool
  lower : Bool
  strict : Bool
  idx : Nat
  literal : Option Nat := none

def Bound.test (g : Bound) (x y : DSL.Expr) : DSL.Expr :=
  let v := if g.second then y else x
  let u := match g.literal with
    | some n => DSL.Expr.lit n
    | none => .arg g.idx
  let a := if g.lower then u else v
  let b := if g.lower then v else u
  if g.strict then .lt a b else .le a b

def Bound.holds (g : Bound) (i : Input) (x y : Nat) : Bool :=
  let v := if g.second then y else x
  let u := match g.literal with
    | some n => n
    | none => arg i (4+32*g.idx)
  let a := if g.lower then u else v
  let b := if g.lower then v else u
  if g.strict then decide (a < b) else decide (a ≤ b)

theorem Bound.semantic (g : Bound) {c : DSL.Context} {i : Input} {x y : Nat} {a b : DSL.Expr}
    (left : a.eval c = some x) (right : b.eval c = some y)
    (decoded : c.args[g.idx]? = some (arg i (4+32*g.idx))) :
    (g.test a b).eval c = some 1 ↔ g.holds i x y = true := by
  rcases g with ⟨_ | _, _ | _, _ | _, j, _ | n⟩ <;>
    simp [test, holds, DSL.Expr.eval, left, right, decoded] at *

def Tests (gs : List Bound) (c : DSL.Context) (a b : DSL.Expr) :=
  ∀ g ∈ gs, (g.test a b).eval c = some 1

theorem tests_iff (gs : List Bound) {c : DSL.Context} {i : Input} {x y : Nat} {a b : DSL.Expr}
    (left : a.eval c = some x) (right : b.eval c = some y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (arg i (4+32*g.idx))) :
    Tests gs c a b ↔ gs.all (·.holds i x y) = true := by
  rw [Tests,List.all_eq_true]
  exact forall_congr' fun g => forall_congr' fun h => g.semantic left right (decoded g h)

end FormalEVM.IR.Auto.ServiceLimits
