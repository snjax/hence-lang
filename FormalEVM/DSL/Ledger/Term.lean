import FormalEVM.DSL.Ledger.Alias

/- Interval and symbolic safety checks apply to every intermediate value.
   In particular, an operation is not allowed to rely on EVM wraparound. -/
namespace FormalEVM.DSL.Ledger

structure Range where
  lo : Nat
  hi : Nat

def Range.Holds (r : Range) (v : Nat) := r.lo ≤ v ∧ v ≤ r.hi

def Calc.range (a b : Range) : Calc → Range
  | .add => ⟨a.lo+b.lo,a.hi+b.hi⟩
  | .sub => ⟨a.lo-b.hi,a.hi-b.lo⟩
  | .mul => ⟨a.lo*b.lo,a.hi*b.hi⟩
  | .div => ⟨a.lo/b.hi,a.hi/b.lo⟩

def Term.range (total : Nat) : Term → Range
  | .lit n => ⟨n,n⟩
  | .shares => ⟨total,total⟩
  | .units _ => ⟨0,total⟩
  | .combine op a b => op.range (a.range total) (b.range total)

def Calc.domain (a b : Term) (total : Nat) : Calc → Bool
  | .sub => decide ((b.range total).hi ≤ (a.range total).lo) || Alias.dominates a b
  | .div => decide (0 < (b.range total).lo)
  | _ => true

def Term.safe (total : Nat) (pair : Bool) : Term → Bool
  | .lit n => decide (n < 2^256)
  | .shares => true
  | .units second => !second || pair
  | .combine op a b =>
    a.safe total pair && b.safe total pair && op.domain a b total &&
      decide ((op.range (a.range total) (b.range total)).hi < 2^256)

def accounts (pair : Bool) (x y : Nat) := if pair then [x,y] else [x]
def inputs (pair : Bool) : List Ty := if pair then [.address,.address] else [.address]

private theorem bounds {a b : Range} {u v : Nat} (op : Calc)
    (hu : a.Holds u) (hv : b.Holds v) (ok : op = .div → 0 < b.lo) :
    (op.range a b).Holds (op.apply u v) := by
  cases op <;> simp [Calc.range,Calc.apply,Range.Holds] at *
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
    have r := bounds op (ih p).1 (jh q).1 (by
      rintro rfl
      exact of_decide_eq_true dom)
    exact ⟨r,Nat.lt_of_le_of_lt r.2 hi⟩

theorem Term.funded (v : LP.Valid s) (issued : LP.supply s = g) (x y : Nat)
    {op : Calc} {a b : Term} (p : a.safe g pair = true) (q : b.safe g pair = true)
    (dom : op.domain a b g = true) (sub : op = .sub) :
    b.value s x y ≤ a.value s x y := by
  subst op
  rcases Bool.or_eq_true_iff.mp dom with byInterval | byAlias
  · exact Nat.le_trans (bounded v issued x y q).1.2
      (Nat.le_trans (of_decide_eq_true byInterval) (bounded v issued x y p).1.1)
  · exact Alias.sound _ _ _ byAlias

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
    have less := funded v issued x y p q dom
    have hv := (bounded v issued x y q).1
    have nonzero : op = .div → 0 < b.value s x y := by
      rintro rfl
      exact Nat.lt_of_lt_of_le (of_decide_eq_true dom) hv.1
    cases op <;>
      simp [expr,Calc.build,Expr.eval,ih p,jh q,value,Calc.apply] at less nonzero ⊢
    all_goals omega

end FormalEVM.DSL.Ledger
