import FormalEVM.DSL.Fixed.PostExpr

namespace TestFixedPostExpr

structure State where
  x : Nat
  y : Nat

def bound := fixed_post State from "x * y <= result.x * result.y && result.x * result.y < x * y + result.x"

example : bound = fun s t => s.x * s.y ≤ t.x * t.y ∧ t.x * t.y < s.x * s.y + t.x := rfl

-- The field names in the string are independent of surrounding Lean bindings.
def x := 777
def result : State := ⟨9, 1⟩
def changes : State → State → Prop := fixed_post State from
  "(result.x > x && y >= result.y) && ((x + 2) * y == result.x + result.y * 3 && x != result.x)"

example : changes = fun s t =>
    (s.x < t.x ∧ t.y ≤ s.y) ∧ ((s.x + 2) * s.y = t.x + t.y * 3 ∧ s.x ≠ t.x) := rfl

example : (fixed_post State from "(x == 1) && (result.x == x + 1) && y != result.y") =
    fun s t => s.x = 1 ∧ t.x = s.x + 1 ∧ s.y ≠ t.y := rfl

section
local instance : LE Nat := ⟨fun _ _ => True⟩
local instance : LT Nat := ⟨fun _ _ => False⟩
local instance : Add Nat := ⟨fun _ _ => 0⟩
local instance : Mul Nat := ⟨fun _ _ => 0⟩
local instance : Sub Nat := ⟨fun _ _ => 9⟩
local instance : Div Nat := ⟨fun _ _ => 9⟩
def quoted := fixed_post State from "y - result.y == x * y / (x + 1)"
def isolated := fixed_post State from "x + 1 <= result.x && y * 3 < result.y"
end

example : isolated = fun s t => s.x + 1 ≤ t.x ∧ s.y * 3 < t.y := rfl

example : quoted = fun s t =>
    t.y ≤ s.y ∧ 0 < s.x + 1 ∧ s.y - t.y = s.x * s.y / (s.x + 1) := rfl

-- A false domain must invalidate a comparison even when the enclosing
-- product vanishes or both sides of the equality would have been zero.
example : ¬ (fixed_post State from "x - y == 0") ⟨3,4⟩ ⟨0,0⟩ := by decide
example : ¬ (fixed_post State from "0 == (x / y) * 0") ⟨3,0⟩ ⟨0,0⟩ := by decide
example : ¬ (fixed_post State from "0 <= x / (y - y)") ⟨1,1⟩ ⟨0,0⟩ := by decide
example : (fixed_post State from "x / y / 2 == 2") ⟨13,3⟩ ⟨0,0⟩ := by decide

structure Other where
  x : Bool

def unused := 0

example : True := by
  fail_if_success let _p := fixed_post State from "unused == 0"
  fail_if_success let _p := fixed_post State from "result.unused == 0"
  fail_if_success let _p := fixed_post State from "x == missing.y"
  fail_if_success let _p := fixed_post State from "x == x.y"
  fail_if_success let _p := fixed_post State from "x == result"
  fail_if_success let _p := fixed_post State from "result == result"
  fail_if_success let _p := fixed_post State from "result.x.y == x"
  fail_if_success let _p := fixed_post State from "msg.sender == zero"
  fail_if_success let _p := fixed_post State from "true == false"
  fail_if_success let _p := fixed_post State from "x - <= 0"
  fail_if_success let _p := fixed_post State from "0 < result.x // 2"
  fail_if_success let _p := fixed_post State from "x == 2^8"
  fail_if_success let _p := fixed_post State from "x < y || result.x > 0"
  fail_if_success let _p := fixed_post State from "x < y &&"
  fail_if_success let _p := fixed_post State from "x < y && (result.y <= x"
  fail_if_success let _p := fixed_post State from "(x < y))"
  fail_if_success let _p := fixed_post State from "x < y < result.x"
  fail_if_success let _p := fixed_post State from "x == y extra"
  fail_if_success let _p := fixed_post State from "x + result.x"
  fail_if_success let _p := fixed_post State from "by exact True"
  fail_if_success let _p := fixed_post State from ""
  fail_if_success let _p := fixed_post Other from "x == 0"
  fail_if_success let _p := fixed_post Other from "result.x == 0"
  fail_if_success let _p := fixed_post Nat from "0 == 0"
  trivial

end TestFixedPostExpr
