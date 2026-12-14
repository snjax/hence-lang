/-! Explicit checked arithmetic profile. Each intermediate must fit a word.
    The default Nat language keeps its original mathematical semantics. -/
namespace FormalEVM.DSL.Checked

def add (x y : Nat) : Option Nat := if x + y < 2^256 then some (x + y) else none
def sub (x y : Nat) : Option Nat := if y ≤ x then some (x - y) else none
def mul (x y : Nat) : Option Nat := if x * y < 2^256 then some (x * y) else none
def div (x y : Nat) : Option Nat := if y = 0 then none else some (x / y)

inductive Bin where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def Bin.eval : Bin → Nat → Nat → Option Nat
  | .add => DSL.Checked.add
  | .sub => DSL.Checked.sub
  | .mul => DSL.Checked.mul
  | .div => DSL.Checked.div

inductive Test where
  | eq | lt
  deriving DecidableEq, Repr

def Test.eval : Test → Nat → Nat → Nat
  | .eq,x,y => if x = y then 1 else 0
  | .lt,x,y => if x < y then 1 else 0

inductive Expr where
  | arg (index : Nat)
  | lit (value : Nat)
  | bin (op : Bin) (left right : Expr)
  | test (op : Test) (left right : Expr)
  deriving Repr, DecidableEq

def Expr.eval (args : List Nat) : Expr → Option Nat
  | .arg i => args[i]?
  | .lit n => some n
  | .bin op x y => do op.eval (← x.eval args) (← y.eval args)
  | .test op x y => do return op.eval (← x.eval args) (← y.eval args)

end FormalEVM.DSL.Checked
