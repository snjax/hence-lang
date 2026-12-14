import FormalEVM.DSL.Examples.V1
import FormalEVM.DSL.Conservation

namespace FormalEVM.DSL.Examples.V1

-- A scoped numeral lets omega check all rounding and product inequalities
-- again at link time, without introducing a runtime-valued fee.
scoped notation "v1NetPermille" => (997 : Nat)

def exactIn (x y dx : Nat) : Nat := v1NetPermille * dx * y / (1000 * x + v1NetPermille * dx)
def exactOut (x y dy : Nat) : Nat := 1000 * x * dy / (v1NetPermille * (y - dy)) + 1

def Fair (x y dx dy : Nat) : Prop := 1000 * (x * dy) ≤ v1NetPermille * (dx * (y - dy))

variable {x y dx dy : Nat}

/-- Every natural input, including values larger than one EVM word. -/
theorem input_optimal (hx : 0 < x) :
    dy ≤ exactIn x y dx ↔ (1000 * x + v1NetPermille * dx) * dy ≤ v1NetPermille * dx * y := by
  unfold exactIn
  rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm dy]

/-- V1 deliberately adds one even for exact division. -/
theorem output_optimal (hy : dy < y) :
    exactOut x y dy ≤ dx ↔ 1000 * (x * dy) < v1NetPermille * (dx * (y - dy)) := by
  unfold exactOut
  rw [Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.mul_assoc]
  have perm : dx * (v1NetPermille * (y - dy)) = v1NetPermille * (dx * (y - dy)) := by ac_rfl
  rw [perm]

theorem input_bound (hx : 0 < x) (hy : 0 < y) (dx : Nat) : exactIn x y dx < y := by
  unfold exactIn
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_comm y]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hy

theorem input_fair (hx : 0 < x) (y dx : Nat) : Fair x y dx (exactIn x y dx) := by
  have h := (input_optimal hx (dx := dx) (dy := exactIn x y dx)).mp (Nat.le_refl _)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc v1NetPermille,Nat.mul_assoc v1NetPermille] at h
  unfold Fair
  rw [Nat.mul_sub dx, Nat.mul_sub v1NetPermille]
  omega

theorem output_fair (hy : dy < y) (x : Nat) : Fair x y (exactOut x y dy) dy :=
  Nat.le_of_lt ((output_optimal hy (x := x)).mp (Nat.le_refl _))

theorem Fair.product (fair : Fair x y dx dy) (fits : dy ≤ y) :
    x * y ≤ (x + dx) * (y - dy) := by
  have h : x * (y - dy) + x * dy = x * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel fits]
  rw [Nat.add_mul]
  unfold Fair at fair
  omega

inductive Direction where
  | aToB
  | bToA
  deriving DecidableEq

def Direction.input : Direction → Key
  | .aToB => .scalar "reserveA"
  | .bToA => .scalar "reserveB"

def Direction.output : Direction → Key
  | .aToB => .scalar "reserveB"
  | .bToA => .scalar "reserveA"

theorem Direction.distinct (d : Direction) : d.input ≠ d.output := by
  cases d <;> decide

def Direction.update (d : Direction) (s : State) (dx dy : Nat) : State :=
  replace (credit s d.input dx) d.output (s d.output - dy)

theorem Direction.reserveIn (d : Direction) (s : State) (dx dy : Nat) :
    d.update s dx dy d.input = s d.input + dx := by
  simp [update,credit,replace,Ne.symm d.distinct]

theorem Direction.reserveOut (d : Direction) (s : State) (dx dy : Nat) :
    d.update s dx dy d.output = s d.output - dy := by simp [update,replace]

theorem Direction.equations_iff (d : Direction) (s next : State) (dx dy : Nat) :
    Equations [.credit d.input dx,.debit d.output dy] s next ↔
    dy ≤ s d.output ∧ next = d.update s dx dy := by
  constructor
  · intro eq
    have h := eq d.output
    simp [equation,Equation.holds,Update.target,d.distinct] at h
    refine ⟨h.1,funext fun k => ?_⟩
    by_cases input : d.input = k
    · subst k
      rw [reserveIn]
      simpa [equation,Equation.holds,Update.target,Ne.symm d.distinct] using eq d.input
    by_cases output : d.output = k
    · subst k
      rw [reserveOut]
      omega
    · rw [eq.frame (by simp [Update.target,input,output])]
      simp [update,credit,replace,input,output]
  · rintro ⟨fits,rfl⟩ k
    by_cases input : d.input = k
    · subst k
      rw [reserveIn]
      simp [equation,Equation.holds,Update.target,Ne.symm d.distinct]
    by_cases output : d.output = k
    · subst k
      rw [reserveOut]
      simp [equation,Equation.holds,Update.target,d.distinct,fits,Nat.sub_add_cancel]
    · simp [equation,Equation.holds,Update.target,input,output,update,credit,replace]

theorem invariant_iff (s : State) (d : Direction) :
    V1.invariant s ↔
      FieldTotal s "units" (s (.scalar "shares")) ∧
      s (.scalar "shares") * s (.scalar "initialB") ≤ s d.input * s d.output := by
  cases d <;> simp [Contract.invariant,V1,Invariant.holdsAt,Expr.eval,
    Direction.input,Direction.output,Nat.mul_comm]

theorem Direction.preserves {s : State} (d : Direction) (pre : V1.invariant s)
    (fair : Fair (s d.input) (s d.output) dx dy) (fits : dy ≤ s d.output) :
    V1.invariant (d.update s dx dy) := by
  rw [invariant_iff s d] at pre
  rw [invariant_iff _ d, reserveIn,reserveOut]
  have prod := Nat.le_trans pre.2 (fair.product fits)
  cases d <;> simp [FieldTotal,update,credit,replace,input,output] at * <;> exact ⟨pre.1,prod⟩

/-- External custody. Reserves never consult these balances to quote a swap. -/
structure Assets where
  incoming : Nat
  outgoing : Nat

def Backed (d : Direction) (s : State) (a : Assets) : Prop :=
  s d.input ≤ a.incoming ∧ s d.output ≤ a.outgoing

/-- This obligation needs an external asset proof. A true ABI reply alone
    is insufficient. Additional donations are harmless to the backing ratio. -/
def Settled (a b : Assets) (dx dy : Nat) : Prop :=
  a.incoming + dx ≤ b.incoming ∧ a.outgoing ≤ b.outgoing + dy

theorem Backed.after {d : Direction} {s : State} {a b : Assets}
    (pre : Backed d s a) (paid : Settled a b dx dy) : Backed d (d.update s dx dy) b := by
  unfold Backed at *
  unfold Settled at paid
  rw [Direction.reserveIn,Direction.reserveOut]
  omega

end FormalEVM.DSL.Examples.V1
