import Contracts
namespace Uni

-- Two interpreters for the same small straight-line program.
structure Ops (α : Type) where
  constant : Nat → α
  times : α → α → α
  plus : α → α → α
  sub : α → α → α
  div : α → α → α

def amountWithFee (f : Ops α) (a : α) := f.times a (f.constant net)
def inBody (f : Ops α) (n x y : α) :=
  f.div (f.times n y) (f.plus (f.times x (f.constant base)) n)
def outBody (f : Ops α) (b x y : α) :=
  f.plus (f.div (f.times (f.times x b) (f.constant base))
    (f.times (f.sub y b) (f.constant net))) (f.constant 1)

def math : Ops Nat := ⟨id, Nat.mul, Nat.add, Nat.sub, Nat.div⟩
def exactIn (a x y : Nat) := inBody math (amountWithFee math a) x y
def exactOut (b x y : Nat) := outBody math b x y

def binary (op a b : String) := op ++ "(" ++ a ++ ", " ++ b ++ ")"
def yul : Ops String := ⟨toString, binary "times", binary "plus", binary "sub", binary "div"⟩
def prices :=
  "function exactIn(a, x, y) -> q { check(x) check(y) let n := " ++ amountWithFee yul "a" ++
  " q := " ++ inBody yul "n" "x" "y" ++ " }\n" ++
  "function exactOut(b, x, y) -> q { check(x) check(gt(y, b)) q := " ++
  outBody yul "b" "x" "y" ++ " }\n"
end Uni
