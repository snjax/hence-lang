import FormalEVM.DSL.Examples.StableShape

namespace FormalEVM.DSL.Examples.Stable
open StableMath

def Level (s : State) (k : Nat) := Above (s (reserve 30)) (s (reserve 40)) (s (reserve 50)) k

def post (p : Route) (s : State) (amount g : Nat) : State := fun key =>
  if reserve p.input = key then p.u s amount
  else if reserve p.output = key then p.y s - debited g (unit p.output)
  else if treasury p.output = key then s key + admin g (unit p.output)
  else s key

variable {p : Route} {s : State} {amount minimum d v k : Nat}

theorem orient (p : Route) (s : State) (k : Nat) :
    Level s k ↔ Above (p.x s) (p.y s) (p.z s) k := by
  cases p <;> simp [Level,Above,lhs,rhs,weight,Route.x,Route.y,Route.z,Route.input,Route.output,
    Route.third,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,Nat.mul_comm,Nat.mul_assoc,
    Nat.mul_left_comm]

theorem invariant_iff (s : State) :
    Stable.invariant s ↔ s (.scalar "provider") < 2^160 ∧ Level s (s (.scalar "shares")) := by
  simp [Contract.invariant, Stable, Invariant.holdsAt, Expr.eval,Ty.fits, Level, Above, reserve,
    rhs, lhs, weight, fourth]

theorem x_post (p : Route) (s : State) (amount g : Nat) :
    p.x (post p s amount g) = p.u s amount := by simp [Route.x,post]

theorem y_post (p : Route) (s : State) (amount g : Nat) :
    p.y (post p s amount g) = p.y s - debited g (unit p.output) := by
  simp [Route.y,post,reserve,p.separate]

theorem z_post (p : Route) (s : State) (amount g : Nat) :
    p.z (post p s amount g) = p.z s := by
  cases p <;> simp [Route.z,post,reserve,treasury,Route.input,Route.output,Route.third]

theorem scalar_post (p : Route) (s : State) (amount g : Nat) (field : String) :
    post p s amount g (.scalar field) = s (.scalar field) := by simp [post,reserve,treasury]

theorem Priced.level (q : Priced p s amount minimum d v) (pre : Level s k) :
    Level (post p s amount (p.y s - v)) k := by
  rw [orient p,x_post,y_post,z_post]
  exact no_dilution q.hx q.hy q.hz ((orient p s k).mp pre)
    q.cap q.priced (Nat.le_of_lt q.gain) _

theorem Priced.preserves (q : Priced p s amount minimum d v) (pre : Stable.invariant s) :
    Stable.invariant (post p s amount (p.y s - v)) := by
  rw [invariant_iff] at pre ⊢
  rw [scalar_post,scalar_post]
  exact ⟨pre.1,q.level pre.2⟩

theorem Priced.equations (q : Priced p s amount minimum d v) :
    let g := p.y s - v
    Equations [.credit (reserve p.input) (amount * unit p.input),
      .debit (reserve p.output) (debited g (unit p.output)),
      .credit (treasury p.output) (admin g (unit p.output))] s (post p s amount g) := by
  dsimp only
  intro key
  by_cases xi : reserve p.input = key
  · subst key
    simp [post,Route.u,Route.x,equation,Equation.holds,Update.target,treasury,reserve,
      Ne.symm p.separate]
  by_cases yo : reserve p.output = key
  · subst key
    have fits := q.covered
    simp [Route.y,reserve] at fits
    simp [post,Route.y,equation,Equation.holds,Update.target,treasury,reserve,p.separate,
      fits,Nat.sub_add_cancel]
  by_cases adminKey : treasury p.output = key <;>
    simp [post,equation,Equation.holds,Update.target,xi,yo,adminKey]

end FormalEVM.DSL.Examples.Stable
