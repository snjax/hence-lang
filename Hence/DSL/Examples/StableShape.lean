import Hence.DSL.Examples.Stable
import Hence.DSL.Examples.StableAccounting

namespace Hence.DSL.Examples.Stable
open StableMath

inductive Route where
  | ab | ac | ba | bc | ca | cb
  deriving DecidableEq

def Route.name : Route → String
  | .ab => "swapAB" | .ac => "swapAC" | .ba => "swapBA"
  | .bc => "swapBC" | .ca => "swapCA" | .cb => "swapCB"

def Route.input : Route → Nat
  | .ab | .ac => 30
  | .ba | .bc => 40
  | .ca | .cb => 50

def Route.output : Route → Nat
  | .ba | .ca => 30
  | .ab | .cb => 40
  | .ac | .bc => 50

def Route.third : Route → Nat
  | .bc | .cb => 30
  | .ac | .ca => 40
  | .ab | .ba => 50

def unit (coin : Nat) : Nat := if coin = 30 then 1 else 10^12

theorem unit_pos (coin : Nat) : 0 < unit coin := by unfold unit; split <;> decide

def reserve (coin : Nat) := Key.field "reserve" coin
def treasury (coin : Nat) := Key.field "accrued" coin

def Route.x (p : Route) (s : State) := s (reserve p.input)
def Route.y (p : Route) (s : State) := s (reserve p.output)
def Route.z (p : Route) (s : State) := s (reserve p.third)
def Route.u (p : Route) (s : State) (amount : Nat) := p.x s + amount * unit p.input

/- This is an equality decomposition of the generated AST, used for rewriting
   shared subexpressions once in the proof. No part of it is an input axiom. -/
namespace Terms
def r (a : Nat) := Expr.field "reserve" (.addr a)
def w (p : Route) := Expr.mul (.mul (.mul (.lit 27) (r p.input)) (r p.output)) (r p.third)
def q (t : Expr) := Expr.mul (.mul (.mul t t) t) t
def sum (p : Route) := Expr.add (.add (r p.input) (r p.output)) (r p.third)
def d (p : Route) := Expr.boundary 2 (.mul (.lit 2) (sum p))
  (.le (.mul (.mul (.lit stableRate) (sum p)) (w p))
    (.add (.mul (.mul (.lit stableSlope) (.arg 2)) (w p)) (q (.arg 2))))
def dx (p : Route) := Expr.mul (.arg 0) (.lit (unit p.input))
def u (p : Route) := Expr.add (r p.input) (dx p)
def nextW (p : Route) := Expr.mul (.mul (.mul (.lit 27) (u p)) (.arg 2)) (r p.third)
def v (p : Route) := Expr.boundary 2 (q (d p))
  (.le (.add (.mul (.mul (.lit stableSlope) (d p)) (nextW p)) (q (d p)))
    (.mul (.mul (.lit stableRate) (.add (.add (u p) (.arg 2)) (r p.third))) (nextW p)))
def gross (p : Route) := Expr.sub (r p.output) (v p)
def charge (p : Route) := Expr.div (gross p) (.lit stableFeeDivisor)
def cut (p : Route) := Expr.div (.div (charge p) (.lit stableAdminDivisor)) (.lit (unit p.output))
def paid (p : Route) := Expr.div (.sub (gross p) (charge p)) (.lit (unit p.output))
def debit (p : Route) := Expr.mul (.add (paid p) (cut p)) (.lit (unit p.output))
def pull : Signature := ⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩
def push : Signature := ⟨"transfer",[.address,.uint],.bool,.nonpayable⟩
def check (e : Expr) : Rule := ⟨[],.check e⟩
def guard (e : Expr) : Rule := ⟨[],.require e none⟩

def method (p : Route) : Method := {
  name := p.name, inputs := [.uint,.uint], output := .uint, mutability := .nonpayable
  body := [
    check (.addr p.input),check (.addr p.output),check (.addr p.third),
    check (.lit (unit p.input)),check (.lit (unit p.output)),check (.arg 0),check (.arg 1),
    guard (.lt (.lit 0) (.arg 0)),guard (.lt (.lit 0) (.arg 1)),guard (.ne .sender (.addr 257)),
    check (dx p),check (r p.input),check (r p.output),check (r p.third),check (dx p),
    guard (.lt (.lit 0) (r p.input)),guard (.lt (.lit 0) (r p.output)),
    guard (.lt (.lit 0) (r p.third)),check (w p),check (d p),check (u p),check (v p),
    guard (.lt (v p) (r p.output)),check (gross p),check (charge p),check (cut p),check (paid p),
    guard (.le (.arg 1) (paid p)),check (.addr p.input),check (.arg 0),
    ⟨[],.enterTransient⟩,
    ⟨[],.call ⟨.addr p.input,pull,[.sender,.addr 257,.arg 0],.certified "Token",.closed⟩⟩,
    guard (.response 0),
    ⟨[],.call ⟨.addr p.output,push,[.sender,paid p],.certified "Token",.closed⟩⟩,
    guard (.response 1),
    ⟨[],.write (r p.input) (.credit (dx p))⟩,⟨[],.write (r p.output) (.debit (debit p))⟩,
    ⟨[],.write (.field "accrued" (.addr p.output)) (.credit (cut p))⟩,
    ⟨[],.emit ⟨"Exchange",[.address,.address,.address,.uint,.uint,.uint],
      [.sender,.addr p.input,.addr p.output,.arg 0,paid p,cut p]⟩⟩,check (paid p)]
  result := paid p
}

theorem lookup (p : Route) : Stable.method p.name = some (method p) := by
  cases p <;> rfl

variable {s : State} {amount minimum exact : Nat}

theorem eval_d (p : Route) (sender amount minimum : Nat) (s : State) (static : Bool)
    (responses extra : List Nat) :
    (d p).eval {args := amount::minimum::extra,sender,read := s,static,responses} =
    solveD (p.x s) (p.y s) (p.z s) := by
  simp [d,sum,r,w,q,Expr.eval,solveD,Route.x,Route.y,Route.z,reserve]
  rfl

theorem eval_v (p : Route) (hd : solveD (p.x s) (p.y s) (p.z s) = some exact)
    (sender amount minimum : Nat) (static : Bool) (responses : List Nat) :
    (v p).eval {args := [amount,minimum],sender,read := s,static,responses} =
    solveY (p.u s amount) (p.z s) exact := by
  simp [v,q,Expr.eval,nextW,u,dx,r,eval_d,hd]
  rfl

end Terms

theorem Route.separate (p : Route) : p.input ≠ p.output := by cases p <;> decide
theorem Route.wireIn (p : Route) : p.input < 2^160 := by cases p <;> decide
theorem Route.wireOut (p : Route) : p.output < 2^160 := by cases p <;> decide

/-- The two adjacent polynomial tests and ABI conditions characterize a
    successful exchange. Neither root belongs to the external arguments. -/
structure Priced (p : Route) (s : State) (amount minimum d v : Nat) : Prop where
  hx : 0 < p.x s
  hy : 0 < p.y s
  hz : 0 < p.z s
  cap : Boundary.Crosses (upperD (p.x s) (p.y s) (p.z s)) d
  priced : Boundary.Crosses (upperY (p.u s amount) (p.z s) d) v
  positive : 0 < amount
  limit : 0 < minimum
  gain : v < p.y s
  enough : minimum ≤ payout (p.y s - v) (unit p.output)
  wire : amount < 2^256
  fit : payout (p.y s - v) (unit p.output) < 2^256

variable {p : Route} {s : State} {amount minimum d v : Nat}

theorem Priced.fees (q : Priced p s amount minimum d v) :
    admin (p.y s - v) (unit p.output) < 2^256 := by
  apply Nat.lt_of_le_of_lt _ q.fit
  apply Nat.div_le_div_right
  unfold fee
  omega

theorem Priced.hd (q : Priced p s amount minimum d v) :
    solveD (p.x s) (p.y s) (p.z s) = some d := solveD_iff.mpr q.cap

theorem Priced.hv (q : Priced p s amount minimum d v) :
    solveY (p.u s amount) (p.z s) d = some v :=
  (solveY_iff (Nat.add_pos_left q.hx _) q.hz (d_pos q.hx q.hy q.hz q.hd)).mpr q.priced

theorem Priced.unique {e w : Nat} (q : Priced p s amount minimum d v)
    (q' : Priced p s amount minimum e w) : d = e ∧ v = w := by
  have eq := Option.some.inj (q.hd.symm.trans q'.hd)
  subst e
  exact ⟨rfl,Option.some.inj (q.hv.symm.trans q'.hv)⟩

theorem Priced.covered (_q : Priced p s amount minimum d v) :
    debited (p.y s - v) (unit p.output) ≤ p.y s :=
  Nat.le_trans (debit_bound ..) (Nat.sub_le ..)

end Hence.DSL.Examples.Stable
