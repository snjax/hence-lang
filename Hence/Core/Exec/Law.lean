import Hence.Core.Exec.Term
import Hence.Core.Math.Cut
import Hence.Core.Math.Power
import Hence.Core.Math.Division

/-! What a loop keeps. A cut point names the words that change in a loop, an
invariant and a measure. All of it is data that anybody may supply: a wrong
annotation leaves an open condition and never a wrong theorem. -/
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

/-- The rounds that remain, or more. -/
inductive Rank where
  | num (a : Num)
  | clog (a : Num)
  | newton (degree order precision : Nat) (below : List Num) (slope const x : Num)
  | division (divisor rest : Num)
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

def Rank.den (v : List Nat) : Rank → Nat
  | .num a => a.den v 0
  | .clog a => Math.clog (a.den v 0)
  | .newton k K W p m c x => Newton.left (curve v p m c) k K W (x.den v 0)
  | .division b r => Division.left (b.den v 0) (r.den v 0)

/-- Where a word stands at a cut point, or how it is computed there. -/
inductive Site where
  | stack (i : Nat)
  | memory (off : Nat)
  | word (w : W)
  /-- What stood there at the branch where the paths parted. -/
  | oldStack (i : Nat)
  | oldMemory (off : Nat)
  | oldStore (slot : W)
  /-- A field of such a word: `bits` bits from bit `shift` on. -/
  | oldField (slot : W) (shift bits : Nat)
  deriving DecidableEq, Repr, Hashable

/-- The head of a loop. `vars` are the only places that a round changes, `args`
the words that the invariant speaks about, `bound` limits the returns to the
head and `price` the gas of one of them. A place where paths meet is a head
without rounds. `split` is the branch where they part, if they shall go on as
one, and `arms` the gas that they use up to the head. `names` are the places of
the stack that get a variable of their own when a path passes, such as the
arguments where a function begins. -/
structure Cut where
  pc : Nat
  vars : List Site
  args : List Site
  law : Law
  rank : Rank
  bound : Nat
  price : Nat
  split : Option Nat := none
  arms : Nat := 0
  names : List Nat := []
  deriving DecidableEq, Repr, Hashable

/-- Without a branch before it, a place where paths meet is a place like any other. So is one that only
gives names. -/
def Cut.passed (c : Cut) : Bool := c.bound = 0 && (c.split.isSome || !c.names.isEmpty)

/-- What a path owes that ends at the head of a loop. -/
inductive Owed where
  /-- The first arrival. -/
  | start (c : Cut) (now : List W)
  /-- A round is over. `from_` is the gas at its beginning, for reports only. -/
  | round (c : Cut) (now before : List W) (from_ : Nat)
  /-- A call begins that leaves methods open. It is the last one that the state lists.
  The tables have to make sense now, see `Leaf.Shows`. -/
  | window
  /-- A library is asked at `pc`. It can handle these arguments. -/
  | bounds (pc : Nat) (law : Law) (args : List W)
  deriving DecidableEq, Repr, Hashable

variable [EVM.Hash]

def Owed.holds (ρ : Val) : Owed → Prop
  | .start c now => c.law.holds (now.map (W.den ρ)) 0 ∧ c.rank.den (now.map (W.den ρ)) ≤ c.bound
  | .round c now before _ => c.law.holds (now.map (W.den ρ)) 0 ∧
      c.rank.den (now.map (W.den ρ)) < c.rank.den (before.map (W.den ρ))
  | .window => True
  | .bounds _ law args => law.holds (args.map (W.den ρ)) 0

end Hence.Core.Exec
