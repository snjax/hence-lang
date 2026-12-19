"""Exercise the Fixed arithmetic boundary across a real .olean import."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build


LIBRARY = """import Hence.DSL.Fixed.Contract
namespace Library
def delta (x y : Nat) := x - y
abbrev debit (x : Nat) := delta x 5
def ratio (x y : Nat) := Nat.div x y
def rem (x y : Nat) := x % y
opaque unknown (x : Nat) : Nat := x / 0
axiom amount : Nat
axiom lie : 5 ≤ 3
theorem bogus : 5 ≤ 3 := lie
def cheat := Hence.DSL.UInt.subExact 3 5 bogus

def plusOne (x : Nat) := x + 1
def half (x : Nat) := Hence.DSL.UInt.divFloor x 2 (by decide)
def odd (x : Nat) := Hence.DSL.UInt.remainder x 2 (by decide)
def discount (x : Nat) := Hence.DSL.UInt.subExact (x + 1) 1 (by omega)
def covered (x y : Nat) := Hence.DSL.Checked.sub x y
end Library
"""

CONSUMER = """import UIntLibrary
import Hence.DSL.Fixed.Declarations
import Hence.DSL.Source.Expressions
open Hence DSL.Fixed DSL.Fixed.Concise

-- Acceptance in the Auto model does not depend on an optimizer or a solver.
#guard DSL.Expr.eval (.sub (.lit 3) (.lit 5)) {} == none
#guard DSL.Expr.eval (.div (.lit 3) (.lit 0)) {} == none
#guard DSL.Expr.eval (.mul (.lit 0) (.div (.lit 3) (.lit 0))) {} == none
#guard DSL.Expr.eval (.sub (.lit 3) (.lit 3)) {} == some 0
#guard DSL.Expr.eval (.div (.lit 3) (.lit 4)) {} == some 0
#guard DSL.Expr.eval (.add (.lit (2^256)) (.lit 1)) {} == some (2^256 + 1)

contract Good (s, _msg) {
  state total, divisor : UInt
  invariant Library.plusOne s.total = s.total + 1 ∧ s.total / s.divisor ≤ s.total
  view half() : uint256 => Library.half s.total
  view odd() : uint256 => Library.odd s.total
  external burn(n : uint256) => do
    let t ← Library.covered s.total n
    update s {total = Library.discount t}
}

example : ¬ (declared_invariant Good) ⟨3, 0⟩ := by decide
example : (declared_invariant Good) ⟨3, 2⟩ := by decide
#guard Library.debit 3 == 0 && Library.ratio 3 0 == 0 && Library.rem 3 0 == 3
#guard Library.covered 3 5 == none
#guard (DSL.Source.tokenize ("Nat UInt NatFee \\"Nat\\"".toUTF8.data.toList.map UInt8.toNat))
  matches .ok ["UInt", "UInt", "NatFee", "\\"", "Nat"]

/-- error: unchecked arithmetic in Library.delta, put it directly in the invariant or use checked -/
#guard_msgs in
#check (fixed_predicate% (Library.debit 3 = 0))
/-- error: unchecked arithmetic in Library.ratio, put it directly in the invariant or use checked -/
#guard_msgs in
#check (fixed_execution% (Library.ratio 3 0))
/-- error: unchecked arithmetic in Library.rem, put it directly in the invariant or use checked -/
#guard_msgs in
#check (fixed_predicate% (Library.rem 3 0 = 3))
/-- error: cannot inspect Fixed dependency Library.unknown, use a transparent definition -/
#guard_msgs in
#check (fixed_execution% (Library.unknown 3))
/-- error: cannot inspect Fixed dependency Library.amount, use a transparent definition -/
#guard_msgs in
#check (fixed_execution% Library.amount)
/-- error: unapproved axiom Library.lie in Fixed proof Library.bogus -/
#guard_msgs in
#check (fixed_execution% Library.cheat)

example : Nat.pred 0 = 0 ∧ Nat.modCore 3 0 = 3 ∧ Nat.divExact 0 0 (by decide) = 0 := by decide +kernel
#guard_msgs (drop info) in
#check_failure (fixed_execution% (Nat.pred 0))
#guard_msgs (drop info) in
#check_failure (fixed_execution% (Nat.modCore 3 0))
#guard_msgs (drop info) in
#check_failure (fixed_execution% (Nat.divExact 0 0 (by decide)))
#guard_msgs (drop info) in
#check_failure (show List (Endpoint Good.State) from api (s, _msg) {
  view bad() : uint256 => Library.debit s.total
})
#guard_msgs (drop info) in
#check_failure (show Constructor Good.State from creation (_msg) () => pure ⟨Library.ratio 3 0, 5⟩)

namespace Manual
structure State where
  x : Nat
def «invariant» (s : State) := s.x - 5 = 0
end Manual

/-- error: missing UInt domain obligation, declare the state condition with invariant -/
#guard_msgs in
#check (declared_invariant Manual)

namespace BadConstructor
abbrev State := Good.State
def init : Constructor State := boot [] fun _ =>
  (pure ⟨Library.debit 3, 1⟩ : Flow State)
end BadConstructor

/-- error: unchecked arithmetic in Library.delta, put it directly in the invariant or use checked -/
#guard_msgs in
#check (declared_invariant BadConstructor)

namespace Bypass
abbrev State := Good.State
def methods := [query "bad" [] .uint fun (s : State) _ => (pure (Library.ratio s.total 0) : Flow Nat)]
end Bypass

/-- error: unchecked arithmetic in Library.ratio, put it directly in the invariant or use checked -/
#guard_msgs in
#check (declared_invariant Bypass)
"""


def main():
    root = lake_build.ROOT
    lake_build.build("Hence.DSL.Fixed.Contract", "Hence.DSL.Fixed.Declarations",
                     "Hence.DSL.Source.Expressions")
    env = lake_build.lean_environment(root)
    with TemporaryDirectory() as folder:
        env["LEAN_PATH"] = folder + os.pathsep + env["LEAN_PATH"]
        for name, code in (("UIntLibrary", LIBRARY), ("Consumer", CONSUMER)):
            source = Path(folder) / f"{name}.lean"
            source.write_text(code)
            lake_build.read(["lean", "--trust=0", f"--root={folder}", "-o",
                             source.with_suffix(".olean"), source], cwd=root, check=True, env=env)
    print("UInt arithmetic and Lean import checks passed")


if __name__ == "__main__":
    main()
