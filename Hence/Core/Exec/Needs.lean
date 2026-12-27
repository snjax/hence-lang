import Hence.Core.Exec.Abi
import Hence.Core.Math.Cut
import Hence.Core.Math.Power
import Hence.Core.Math.Division

/-! What the methods of a library may expect of their arguments, as a part of its statement `Library`. The conditions
are data in a small language about numbers. The prover states what a loop keeps in the same language, see `Exec/Law.lean`. -/
namespace Hence.Core.Exec
open Math

inductive Rel where
  | le | lt | eq
  deriving DecidableEq, Repr, Hashable

inductive NumOp where
  | add | sub | mul | div | mod | pow | min | max
  deriving DecidableEq, Repr, Hashable

/-- A number computed without a bound. `arg i` is a word at the cut point and
`it` the unknown of a test. -/
inductive Num where
  | arg (i : Nat)
  | it
  | lit (n : Nat)
  | op (o : NumOp) (a b : Num)
  | test (r : Rel) (a b x y : Num)
  deriving DecidableEq, Repr, Hashable

inductive Law where
  | yes
  | rel (r : Rel) (a b : Num)
  | not (a : Law)
  | and (a b : Law)
  | or (a b : Law)
  /-- `x` bounds every solution of `below ≤ slope*z + const`. -/
  | top (below : List Num) (slope const x : Num)
  /-- A search over powers of two for the end of the solutions. -/
  | octave (below : List Num) (slope const top lo hi : Num)
  /-- A bisection for the end of the solutions of a test. -/
  | halving (test : Law) (top lo hi : Num)
  /-- `x` is a part of `base^exponent` and `left` counts the factors that are missing. -/
  | power (base exponent x left : Num)
  /-- Repeated squaring for `base^exponent`, where every number stops at `cap+1`. -/
  | capped (base exponent cap x y left : Num)
  /-- `q` is a part of the quotient and `rest` what is left of the dividend. -/
  | quotient (dividend divisor q rest : Num)
  deriving DecidableEq, Repr, Hashable

def Rel.holds : Rel → Nat → Nat → Prop
  | .le, a, b => a ≤ b
  | .lt, a, b => a < b
  | .eq, a, b => a = b

instance (r : Rel) (a b : Nat) : Decidable (r.holds a b) := by
  cases r <;> (unfold Rel.holds; infer_instance)

def NumOp.eval : NumOp → Nat → Nat → Nat
  | .add, a, b => a+b
  | .sub, a, b => a-b
  | .mul, a, b => a*b
  | .div, a, b => a/b
  | .mod, a, b => a%b
  | .pow, a, b => a^b
  | .min, a, b => Nat.min a b
  | .max, a, b => Nat.max a b

def Num.den (v : List Nat) (n : Nat) : Num → Nat
  | .arg i => v[i]?.getD 0
  | .it => n
  | .lit k => k
  | .op o a b => o.eval (a.den v n) (b.den v n)
  | .test r a b x y => if r.holds (a.den v n) (b.den v n) then x.den v n else y.den v n

/-- `v` lists the words of the cut point. -/
def curve (v : List Nat) (below : List Num) (slope const : Num) : Convex :=
  ⟨below.map (Num.den v 0),slope.den v 0,const.den v 0⟩

def Law.holds (v : List Nat) (n : Nat) : Law → Prop
  | .yes => True
  | .rel r a b => r.holds (a.den v n) (b.den v n)
  | .not a => ¬ a.holds v n
  | .and a b => a.holds v n ∧ b.holds v n
  | .or a b => a.holds v n ∨ b.holds v n
  | .top p m c x => Top (curve v p m c).Below (x.den v 0)
  | .octave p m c e lo hi => Octave.Inv (curve v p m c).Below (e.den v 0) (lo.den v 0) (hi.den v 0)
  | .halving t h lo hi => Halving.Inv (fun z => t.holds v z) (h.den v 0) (lo.den v 0) (hi.den v 0)
  | .power b n x l => Power.Inv (b.den v 0) (n.den v 0) (x.den v 0) (l.den v 0)
  | .capped b n c x y l => Power.Capped (b.den v 0) (n.den v 0) (c.den v 0) (x.den v 0) (y.den v 0) (l.den v 0)
  | .quotient a b q r => Division.Inv (a.den v 0) (b.den v 0) (q.den v 0) (r.den v 0)

/-- What each method may expect of its arguments, by signature. -/
abbrev Needs := List (String × Law)

/-- The arguments in this calldata are what the method expects. -/
def Needs.Hold (N : Needs) (p : Core.Spec) (data : EVM.Bytes) : Prop :=
  ∀ m l, Abi.target p data = some m → N.lookup m.canonical = some l → l.holds (Abi.head data (Abi.words m.inputs)) 0

theorem Needs.none (p : Core.Spec) (data : EVM.Bytes) : Needs.Hold [] p data := fun _ _ _ h => nomatch h

end Hence.Core.Exec
