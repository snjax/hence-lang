import Hence.Core.Exec.Term
import Hence.Core.Exec.Needs

/-! What a loop keeps. A cut point names the words that change in a loop, an
invariant and a measure. All of it is data that anybody may supply: a wrong
annotation leaves an open condition and never a wrong theorem. -/
namespace Hence.Core.Exec
open Math

/-- The rounds that remain, or more. -/
inductive Rank where
  | num (a : Num)
  | clog (a : Num)
  | newton (degree order precision : Nat) (below : List Num) (slope const x : Num)
  | division (divisor rest : Num)
  deriving DecidableEq, Repr, Hashable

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
