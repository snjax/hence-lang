import Hence.Core.Tactic.Distinct
import Hence.Core.Math.Solve

/-!
Recognize a polynomial constraint in one unknown as an instance of `Convex`.

`convex_form` proves `∀ x, l x ≤ r x ↔ Convex.Below ?f x` when `r` is affine (a maximum) and
`∀ x, ¬ l x ≤ r x ↔ Convex.Below ?f x` when `l` is affine (a minimum), and assigns `?f`.
Terms are built from the unknown, terms without it, sums, products and literal powers.
`convex_shape` discharges `Newton.Shape`.
-/
namespace Hence.Core.Math.Poly

def add : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: add p q

def scale (c : Nat) : List Nat → List Nat
  | [] => []
  | a :: p => c*a :: scale c p

def mul : List Nat → List Nat → List Nat
  | [], _ => []
  | [a], q => scale a q
  | a :: b :: p, q => add (scale a q) (0 :: mul (b :: p) q)

def power (p : List Nat) : Nat → List Nat
  | 0 => [1]
  | 1 => p
  | n+2 => mul (power p (n+1)) p

theorem eval_add (p q : List Nat) (x : Nat) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => simp only [add,eval,ih]; grind

theorem eval_scale (c : Nat) (p : List Nat) (x : Nat) : eval (scale c p) x = c * eval p x := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih => simp only [scale,eval,ih]; grind

theorem eval_mul (p q : List Nat) (x : Nat) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih =>
    cases p with
    | nil => simp [mul,eval,eval_scale]
    | cons b p =>
      rw [mul,eval_add,eval_scale]
      change a*eval q x + (0 + x*eval (mul (b::p) q) x) = (a + x*eval (b::p) x)*eval q x
      rw [ih]; grind

theorem eval_power (p : List Nat) (n x : Nat) : eval (power p n) x = eval p x ^ n := by
  match n with
  | 0 => simp [power,eval]
  | 1 => simp [power]
  | n+2 => rw [power,eval_mul,eval_power p (n+1) x,← Nat.pow_succ]

/-- The coefficients `p` represent the function `g`. -/
def Form (p : List Nat) (g : Nat → Nat) : Prop := ∀ x, g x = eval p x

variable {p q : List Nat} {g h : Nat → Nat}
theorem Form.const (c : Nat) : Form [c] (fun _ => c) := fun x => by simp [eval]
theorem Form.var : Form [0,1] (fun x => x) := fun x => by simp [eval]
theorem Form.add (a : Form p g) (b : Form q h) : Form (Poly.add p q) (fun x => g x + h x) :=
  fun x => by rw [eval_add,← a x,← b x]
theorem Form.mul (a : Form p g) (b : Form q h) : Form (Poly.mul p q) (fun x => g x * h x) :=
  fun x => by rw [eval_mul,← a x,← b x]
theorem Form.pow (a : Form p g) (n : Nat) : Form (power p n) (fun x => g x ^ n) :=
  fun x => by rw [eval_power,← a x]

theorem Form.max₀ {c : Nat} (a : Form p g) (b : Form [c] h) (x : Nat) :
    g x ≤ h x ↔ Convex.Below ⟨p,0,c⟩ x := by
  rw [a x,b x]; simp [Convex.Below,eval]
theorem Form.max₁ {c m : Nat} (a : Form p g) (b : Form [c,m] h) (x : Nat) :
    g x ≤ h x ↔ Convex.Below ⟨p,m,c⟩ x := by
  rw [a x,b x]; simp [Convex.Below,eval,Nat.add_comm,Nat.mul_comm]
theorem Form.min₀ {c d : Nat} (a : Form [c] g) (b : Form (d::q) h) (x : Nat) :
    ¬ g x ≤ h x ↔ Convex.Below ⟨(d+1)::q,0,c⟩ x := by
  rw [a x,b x]; simp only [Convex.Below,eval]; omega
theorem Form.min₁ {c d m : Nat} (a : Form [c,m] g) (b : Form (d::q) h) (x : Nat) :
    ¬ g x ≤ h x ↔ Convex.Below ⟨(d+1)::q,m,c⟩ x := by
  rw [a x,b x]; simp only [Convex.Below,eval,Nat.mul_zero,Nat.add_zero,Nat.mul_comm x m]; omega

open Lean Meta Elab Tactic

/-- A proof of `Form p g` for the function `fun x => e`. -/
partial def reify (x e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e == x then return mkConst ``Form.var
  if !e.containsFVar x.fvarId! then return mkApp (mkConst ``Form.const) e
  match e.getAppFnArgs with
  | (``HAdd.hAdd,#[_,_,_,_,a,b]) => mkAppM ``Form.add #[← reify x a,← reify x b]
  | (``HMul.hMul,#[_,_,_,_,a,b]) => mkAppM ``Form.mul #[← reify x a,← reify x b]
  | (``HPow.hPow,#[_,_,_,_,a,n]) =>
    let some k ← evalNat n | throwError "the exponent is not a literal in{indentExpr e}"
    unless k ≤ 64 do throwError "the degree is too large in{indentExpr e}"
    mkAppM ``Form.pow #[← reify x a,mkRawNatLit k]
  | _ => throwError "not a polynomial in the unknown:{indentExpr e}"

/-- Normalize the coefficient list of a `Form` proof to explicit entries. -/
def normalize (pf : Expr) : MetaM (Array Expr × Expr) := do
  let type ← instantiateMVars (← inferType pf)
  let p := type.getAppArgs[0]!
  let mut s : SimpTheorems := {}
  for n in [``Poly.add,``Poly.scale,``Poly.mul,``Poly.power] do s ← s.addDeclToUnfold n
  for n in [``Nat.mul_zero,``Nat.zero_mul,``Nat.mul_one,``Nat.one_mul,``Nat.add_zero,``Nat.zero_add] do
    s ← s.addConst n
  let ctx ← Simp.mkContext {} #[s] (← getSimpCongrTheorems)
  let (r,_) ← simp p ctx (simprocs := #[← Core.Tactic.simprocs])
  let some (_,entries) := r.expr.listLit? | throwError "coefficients did not normalize:{indentExpr r.expr}"
  let pf ← match r.proof? with
    | none => mkExpectedTypeHint pf (mkAppN type.getAppFn (type.getAppArgs.set! 0 r.expr))
    | some eq => do
      let motive ← withLocalDeclD `p (← inferType p) fun v => do
        mkLambdaFVars #[v] (mkAppN type.getAppFn (type.getAppArgs.set! 0 v))
      mkEqMP (← mkCongrArg motive eq) pf
  return (entries.toArray,pf)

/-- Recognize `l ≤ r` in the unknown `x`. The flag tells whether the constraint has a maximum.
    The proof has type `∀ x, l ≤ r ↔ f.Below x`, or `∀ x, ¬ l ≤ r ↔ f.Below x` for a minimum. -/
def recognize (x l r : Expr) (wantMax : Bool) : MetaM Expr := do
  let (a,ha) ← normalize (← reify x l)
  let (b,hb) ← normalize (← reify x r)
  if wantMax then
    match b.size with
    | 1 => mkAppM ``Form.max₀ #[ha,hb]
    | 2 => mkAppM ``Form.max₁ #[ha,hb]
    | _ => throwError "the right side is not affine in the unknown, coefficients {b}"
  else
    match a.size with
    | 1 => mkAppM ``Form.min₀ #[ha,hb]
    | 2 => mkAppM ``Form.min₁ #[ha,hb]
    | _ => throwError "the left side is not affine in the unknown, coefficients {a}"

/-- `l < r` is `l+1 ≤ r` by definition. -/
private def mkSucc (l : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[l,mkNatLit 1]

/-- Prove `∀ x, l ≤ r ↔ Convex.Below ?f x` or its negated form, assigning `?f`. -/
elab "convex_form" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let pf ← forallBoundedTelescope target (some 1) fun xs body => do
    let some (side,_) := body.iff? | throwError "expected `constraint ↔ Convex.Below ?f x`"
    let (side,max) := match side.not? with | some s => (s,false) | none => (side,true)
    let (l,r) ← match (← whnfR side).getAppFnArgs with
      | (``LE.le,#[_,_,l,r]) | (``GE.ge,#[_,_,r,l]) => pure (l,r)
      | (``LT.lt,#[_,_,l,r]) | (``GT.gt,#[_,_,r,l]) => return ← recognize xs[0]! (← mkSucc l) r max
      | _ => throwError "expected an inequality:{indentExpr side}"
    recognize xs[0]! l r max
  let type ← inferType pf
  unless ← withAssignableSyntheticOpaque (isDefEq target type) do
    throwError "the recognized form{indentExpr type}\ndoes not match{indentExpr target}"
  goal.assign pf
  replaceMainGoal []

/-- Positivity of products and powers of positive factors. -/
syntax "nat_positive" : tactic
macro_rules | `(tactic| nat_positive) => `(tactic| first
  | assumption
  | decide
  | (apply Nat.pow_pos; nat_positive)
  | (apply Nat.mul_pos <;> nat_positive)
  | (apply Nat.add_pos_left; nat_positive)
  | (apply Nat.add_pos_right; nat_positive)
  | omega)

/-- Discharge `Newton.Shape` for explicit coefficients. Side facts come from the context. -/
macro "convex_shape" : tactic => `(tactic|
  (refine ⟨?_,?_,?_,?_⟩
   · simp only [Poly.eval,Nat.zero_mul,Nat.add_zero]
     first | exact Nat.zero_le _ | assumption | (apply Nat.succ_le_of_lt; nat_positive) | omega | grind
   · exact ⟨by decide,Nat.le_refl _⟩
   · simp only [Convex.order,List.getD_cons_succ,List.getD_cons_zero,List.getD_nil]
     first
     | (split <;> decide)
     | (rw [ite_eq_left] <;> first | decide | exact Nat.zero_le _ | exact Nat.le_mul_of_pos_left _ (by nat_positive) | omega | grind)
   · decide))

end Hence.Core.Math.Poly
