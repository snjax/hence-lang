import FormalEVM.DSL.ThreePool.Math

/-! Pure factorization used by both swap and view. In a three-coin pool
    the untouched index is 3-i-j. The retained arguments of solveY must
    preserve their order even if the scaled increment is zero. -/
namespace FormalEVM.ThreePool.Math.Quote
open DSL.ThreePool.Math

def valid (i j : Nat) := i < 3 ∧ j < 3 ∧ i ≠ j

def delta (underlying : Bool) (i dx : Nat) :=
  if underlying then mul dx (unit i) else mulDiv dx (rate i) precision

def scale (underlying : Bool) (j g : Nat) :=
  if underlying then div g (unit j) else payout j g

def pay (underlying : Bool) (fee j g : Nat) : Option Nat := do
  let dy ← scale underlying j g
  sub dy (← charge dy fee)

def first (xp : Triple) (i j x : Nat) :=
  if 3-i-j < i then xp.get (3-i-j) else x

def second (xp : Triple) (i j x : Nat) :=
  if 3-i-j < i then x else xp.get (3-i-j)

def difference (reserve y : Nat) := do sub (← sub reserve y) 1

def afterD (xp : Triple) (a i j dx d : Nat) : Option Nat := do
  let x ← add (xp.get i) dx
  let y ← solveY (first xp i j x) (second xp i j x) a d
  difference (xp.get j) y

def scaled (b : Triple) (a i j dx : Nat) : Option Nat := do
  let xp ← norm b
  let d ← getD xp a
  afterD xp a i j dx d

def amount (underlying : Bool) (b : Triple) (a i j dx : Nat) : Option Nat := do
  gross (← norm b) a i j dx underlying

variable {i j : Nat}

theorem indices (h : valid i j) : i + j ≤ 3 ∧ i < 3 ∧ j < 3 := by
  unfold valid at h
  omega

theorem retained (h : valid i j) (xp : Triple) (a x d : Nat) :
    getYD (xp.set i x) a j d = solveY (first xp i j x) (second xp i j x) a d := by
  unfold valid at h
  obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals obtain rfl|rfl|rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals first | omega | rfl

private theorem commute {α β γ : Type} (x : Option α) (y : Option β) (f : α → β → Option γ) :
    (do let a ← x;let b ← y;f a b) = (do let b ← y;let a ← x;f a b) := by
  cases x <;> cases y <;> rfl

theorem factored (h : valid i j) (u : Bool) (b : Triple) (a dx : Nat) :
    amount u b a i j dx = (do let n ← delta u i dx; scaled b a i j n) := by
  unfold valid at h
  unfold amount scaled
  rw [← commute (norm b) (delta u i dx) (fun xp n =>
    do let d ← getD xp a; afterD xp a i j n d)]
  cases u <;> simp only [gross,delta,getY,guard,h.1,h.2.1,show (i ≠ j) = True from eq_true h.2.2,and_self,↓reduceIte,pure_bind,bind_assoc,Bool.false_eq_true]
  all_goals
    apply congrArg (fun f : Triple → Option Nat => norm b >>= f)
    funext xp
    first | apply congrArg (fun f : Nat → Option Nat => mulDiv dx (rate i) precision >>= f)
          | apply congrArg (fun f : Nat → Option Nat => mul dx (unit i) >>= f)
    funext n
    rw [commute (add (xp.get i) n) (getD xp a) (fun x d =>
      do let y ← getYD (xp.set i x) a j d; sub (← sub (xp.get j) y) 1)]
    simp only [afterD,difference,retained h]

theorem price (u : Bool) (b : Triple) (a fee i j dx : Nat) :
    getDy b a fee i j dx u = (do let g ← amount u b a i j dx;pay u fee j g) := by
  cases u <;> simp only [getDy,amount,pay,scale,bind_assoc,Bool.false_eq_true,↓reduceIte]

end FormalEVM.ThreePool.Math.Quote
