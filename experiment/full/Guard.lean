import full.Precision
import full.Wide

namespace Proof.Guard
open AMM Proof.Curve
open Dispatch (M flag)
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000
abbrev Code := List Nat

-- Straight line EVM fragment. Reject malformed instructions, truncated
-- immediates and stack underflow separately from a failed predicate.
def eval (m : Store) : Code → List Nat → Option (List Nat)
  | [], s => some s
  | 95::tail, s => eval m tail (0::s)
  | 96::b::tail, s => eval m tail (b::s)
  | 97::b::c::tail, s => eval m tail ((256*b+c)::s)
  | 1::tail, x::y::s => eval m tail (add x y::s)
  | 2::tail, x::y::s => eval m tail (mul x y::s)
  | 3::tail, x::y::s => eval m tail (sub x y::s)
  | 9::tail, x::y::z::s => eval m tail ((if z = 0 then 0 else (x*y)%z)::s)
  | 16::tail, x::y::s => eval m tail (flag (x < y)::s)
  | 20::tail, x::y::s => eval m tail (flag (x = y)::s)
  | 21::tail, x::s => eval m tail (flag (x = 0)::s)
  | 25::tail, x::s => eval m tail ((M-1-x)::s)
  | 28::tail, x::y::s => eval m tail ((y / 2^x)::s)
  | 80::tail, _::s => eval m tail s
  | 81::tail, x::s => eval m tail (m x::s)
  | 144::tail, x::y::s => eval m tail (y::x::s)
  | 145::tail, x::y::z::s => eval m tail (z::y::x::s)
  | op::tail, s =>
    if 128 ≤ op ∧ op < 144 then
      match s[op-128]? with
      | some v => eval m tail (v::s)
      | none => none
    else none

def dup (i : Nat) := 127+i
def load (i : Nat) : Code := [97,i/256,i%256,81]
def coin (i : Code) := i ++ [96,32,2,97,1,160,1,81]
def prelude := coin (load 320) ++ coin (load 352) ++
  coin (load 320 ++ load 352 ++ [1,96,3,3]) ++
  load 384 ++ load 1152 ++ load 640 ++ load 992

structure Input where
  a : Nat
  d : Nat
  v : Nat
  w : Nat
  z : Nat
  y : Nat
  x : Nat

def Input.stack (u : Input) (s : List Nat) := u.a::u.d::u.v::u.w::u.z::u.y::u.x::s
def read (m : Store) : Input :=
  let atCoin := fun i => m (add 416 (mul 32 i))
  ⟨m 992,m 640,m 1152,m 384,atCoin (sub 3 (add (m 352) (m 320))),
    atCoin (m 352),atCoin (m 320)⟩

theorem enter (m : Store) (s : List Nat) :
    eval m prelude s = some ((read m).stack s) := by rfl

-- Saturating subtraction is used for both the lower endpoint and
-- the linear coefficient. A negative coefficient implies F < 0.
def sat : Code := [129,129,16,21,145,144,3,2]
def satW (x y : Nat) := mul (sub x y) (flag (flag (x < y) = 0))
theorem saturates (x y : Nat) (hx : x < M) :
    satW x y = x-y := by
  unfold satW sub mul flag M at *
  split <;> simp <;> omega

-- Compute lo and hi from the two top operands. NOT(0) is the modulus.
def wide : Code := [95,25,130,130,9,145,144,2,128,130,16,129,131,3,3,145,80]
def limbs (x y : Nat) (s : List Nat) := x*y%M :: Wide.high (x*y) :: s
theorem wideCode (m : Store) (x y : Nat) (s : List Nat) :
    eval m wide (x::y::s) = some (limbs x y s) := by rfl

-- Comparison keeps the reference pair below the candidate pair.
def compareCode (upper : Bool) : Code :=
  let less := if upper then [16] else [144,16]
  [131,130] ++ less ++ [130,133,20,132,131] ++ less ++ [2,1,145,80,80]

def cmp (upper : Bool) (p q : Nat) :=
  let h := if upper then flag (Wide.high p < Wide.high q) else flag (Wide.high q < Wide.high p)
  let l := if upper then flag (p%M < q%M) else flag (q%M < p%M)
  add (mul l (flag (Wide.high q = Wide.high p))) h

theorem comparison (m : Store) (b : Bool) (p q : Nat) (s : List Nat) :
    eval m (compareCode b) (p%M::Wide.high p::q%M::Wide.high q::s) =
      some (cmp b p q::q%M::Wide.high q::s) := by cases b <;> rfl

-- Stack from top: D^4 lo, D^4 hi, Ann, D, v, w, z, y, x.
def endpoint (post upper : Bool) : Code :=
  let x := if post then 6 else 9
  let y := if post then 5 else 8
  [dup y,96,60,28,96,4,1,dup (y+1)] ++ (if upper then [1] else sat) ++
  -- t, then a*d below a*(x+t+z)+d
  [dup 5,dup 5,2,dup (x+2),dup 3,1,dup 10,1,dup 6,2,dup 7,1] ++ sat ++
  [2,96,27,2,dup 8,dup (x+2),2] ++ wide ++ compareCode upper

def radiusW (y : Nat) := add 4 (y / 2^60)
def term (a x y z d : Nat) :=
  let lin := satW (add d (mul a (add z (add y x)))) (mul a d)
  mul x z * mul 27 (mul lin y)
def value (x y z a d : Nat) (upper : Bool) :=
  term a x (if upper then add y (radiusW y) else satW y (radiusW y)) z d

def Input.amount (u : Input) (post upper : Bool) :=
  value (if post then u.w else u.x) (if post then u.v else u.y) u.z u.a u.d upper

theorem pointCode (m : Store) (u : Input) (post upper : Bool) (q : Nat) (s : List Nat) :
    eval m (endpoint post upper) (q%M::Wide.high q::u.stack s) =
      some (cmp upper (u.amount post upper) q::q%M::Wide.high q::u.stack s) := by
  cases post <;> cases upper <;> rfl
end Proof.Guard
