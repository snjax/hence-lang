import FormalEVM.DSL.LP.State

/- Certify a total view over mathematical values. Bounds are checked at
   every node. Repeated addresses need no distinctness assumptions. -/
namespace FormalEVM.DSL.Ledger

inductive Calc where
  | add | sub | mul | div
  deriving DecidableEq, Repr

inductive Term where
  | lit (n : Nat)
  | shares
  | units (second : Bool)
  | combine (op : Calc) (a b : Term)
  deriving DecidableEq, Repr

def Calc.apply : Calc → Nat → Nat → Nat
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def Calc.build : Calc → Expr → Expr → Expr
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

def Term.expr : Term → Expr
  | .lit n => .lit n
  | .shares => .scalar "shares"
  | .units second => .field "units" (.arg (if second then 1 else 0))
  | .combine op a b => op.build a.expr b.expr

def Term.read : Expr → Option Term
  | .lit n => some (.lit n)
  | .scalar "shares" => some .shares
  | .field "units" (.arg 0) => some (.units false)
  | .field "units" (.arg 1) => some (.units true)
  | .add a b => return .combine .add (← read a) (← read b)
  | .sub a b => return .combine .sub (← read a) (← read b)
  | .mul a b => return .combine .mul (← read a) (← read b)
  | .div a b => return .combine .div (← read a) (← read b)
  | _ => none

def Term.value (s : State) (x y : Nat) : Term → Nat
  | .lit n => n
  | .shares => LP.supply s
  | .units second => LP.balance s (if second then y else x)
  | .combine op a b => op.apply (a.value s x y) (b.value s x y)

end FormalEVM.DSL.Ledger
