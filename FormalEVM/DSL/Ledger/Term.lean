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

structure Range where
  lo : Nat
  hi : Nat

def Range.Holds (r : Range) (v : Nat) := r.lo ≤ v ∧ v ≤ r.hi

def Calc.range (a b : Range) : Calc → Range
  | .add => ⟨a.lo+b.lo,a.hi+b.hi⟩
  | .sub => ⟨a.lo-b.hi,a.hi-b.lo⟩
  | .mul => ⟨a.lo*b.lo,a.hi*b.hi⟩
  | .div => ⟨a.lo/b.hi,a.hi/b.lo⟩

def Calc.domain (a b : Range) : Calc → Bool
  | .sub => decide (b.hi ≤ a.lo)
  | .div => decide (0 < b.lo)
  | _ => true

def Term.range (total : Nat) : Term → Range
  | .lit n => ⟨n,n⟩
  | .shares => ⟨total,total⟩
  | .units _ => ⟨0,total⟩
  | .combine op a b => op.range (a.range total) (b.range total)

def Term.safe (total : Nat) (pair : Bool) : Term → Bool
  | .lit n => decide (n < 2^256)
  | .shares => true
  | .units second => !second || pair
  | .combine op a b =>
    a.safe total pair && b.safe total pair && op.domain (a.range total) (b.range total) &&
      decide ((op.range (a.range total) (b.range total)).hi < 2^256)

def accounts (pair : Bool) (x y : Nat) := if pair then [x,y] else [x]
def inputs (pair : Bool) : List Ty := if pair then [.address,.address] else [.address]

private theorem bounds {a b : Range} {u v : Nat} (op : Calc)
    (hu : a.Holds u) (hv : b.Holds v) (ok : op.domain a b = true) :
    (op.range a b).Holds (op.apply u v) := by
  cases op <;> simp [Calc.range,Calc.apply,Range.Holds,Calc.domain] at *
  · omega
  · omega
  · exact ⟨Nat.mul_le_mul hu.1 hv.1,Nat.mul_le_mul hu.2 hv.2⟩
  · constructor
    · exact Nat.le_trans (Nat.div_le_div_right hu.1) (Nat.div_le_div_left hv.2 (by omega))
    · exact Nat.le_trans (Nat.div_le_div_right hu.2) (Nat.div_le_div_left hv.1 ok)

variable {s : State} {g : Nat} {pair : Bool}

theorem Term.bounded (v : LP.Valid s) (issued : LP.supply s = g) (x y : Nat)
    {e : Term} (safe : e.safe g pair = true) : (e.range g).Holds (e.value s x y) ∧
    e.value s x y < 2^256 := by
  induction e with
  | lit n => simpa [Term.range,Range.Holds,value,Term.safe] using safe
  | shares => simp [Term.range,Range.Holds,value,← issued,v.fits]
  | units b =>
    simp only [Term.range,Range.Holds,value,← issued]
    exact ⟨⟨Nat.zero_le _, v.issued.bound _⟩,v.balance _⟩
  | combine op a b ih jh =>
    simp only [Term.safe,Bool.and_eq_true,decide_eq_true_eq] at safe
    obtain ⟨⟨⟨p,q⟩,dom⟩,hi⟩ := safe
    have r := bounds op (ih p).1 (jh q).1 dom
    exact ⟨r,Nat.lt_of_le_of_lt r.2 hi⟩

theorem Term.eval (v : LP.Valid s) (issued : LP.supply s = g) (x y : Nat)
    {e : Term} (safe : e.safe g pair = true) (sender : Nat) (static : Bool) :
    e.expr.eval {sender,static,args := accounts pair x y,read := s} = some (e.value s x y) := by
  induction e with
  | lit n => rfl
  | shares => rfl
  | units b => cases b <;> cases pair <;> first | rfl | contradiction
  | combine op a b ih jh =>
    simp only [Term.safe,Bool.and_eq_true] at safe
    obtain ⟨⟨⟨p,q⟩,dom⟩,_⟩ := safe
    have hu := (bounded v issued x y p).1
    have hv := (bounded v issued x y q).1
    cases op <;>
      simp [expr,Calc.build,Expr.eval,ih p,jh q,value,Calc.apply,Calc.domain,Range.Holds] at *
    all_goals omega

end FormalEVM.DSL.Ledger
