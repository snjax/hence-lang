import Hence.Core.Tactic.Ordered
import Hence.Core.Tactic.Report

/-!
What the normal form of a path's facts tells the goals on that path: comparisons that stayed open, and the
order of the unknowns.

Whether a word of a longer number is zero can be true and still not follow from the bounds of its parts.
Every goal of a path would ask this again for every fact, with the same facts at hand. What stayed open
while the facts of the path were normalized is kept here, and the first attempts at a goal pass over it.
Only the time of an attempt depends on this: a comparison in the list is never taken as false.

The order of the unknowns fixes how a polynomial is written. With another order every goal would write all
facts anew, and would not find its comparisons in the list.

Both belong to the environment, so paths that are proved at the same time do not see each other's.
-/
namespace Hence.Core.Tactic.Undecided
open Lean

/-- What searches for values have found on a path. Failed attempts are taken back, and this stays: the same search
would only run again, with the same result. -/
structure Found where
  /-- Values that satisfied the facts of some goal on the path. A goal uses them only after a test. -/
  samples : Array (ExprMap Nat) := #[]
  /-- Finished searches: the unknowns and the facts, whether the results of solvers were numbers above the
  solutions, and the values for the unknowns, if there are any. -/
  searches : Array (Array Expr × Array Expr × Bool × Array (Array Nat)) := #[]
  /-- A long search at this stage of the path has found no values that satisfy all facts. -/
  barren : Bool := false
  /-- What proved the last goal: the share of the effort, whether all questions were asked again, and the selection of
  facts. The goals of one path are alike, and the other selections would use up their share on each of them. -/
  chosen : Option (Nat × Bool × Nat) := none
  /-- Closed statements that the integer solver or `omega` could not prove within its limit. Many comparisons of a path
  use the same facts, and each would ask the same again. -/
  refused : ExprSet := {}
  /-- The counterexamples that were reported: the context of the unknowns, their numbers, and whether a fact about all
  numbers was tested on some of them only. A report says them in the names of the source. -/
  examples : Array (LocalContext × Array (Expr × Nat) × Bool) := #[]
  /-- An attempt met a cap `if K < x then K else x` and did not use what it says about `x`, see `hence.core.caps`. -/
  capped : Bool := false
  /-- The hard questions of the path, as hashes: those that went to both solvers. A question that multiplies unknowns goes
  to one solver, which counts its work, so it is none of them. -/
  hard : Ordered.Set UInt64 := {}
  deriving Inhabited

structure Known where
  goals : ExprSet := {}
  atoms : Array Expr := #[]
  /-- Divisors that may be zero, so that a division of two words by them has no value yet. -/
  divisors : Array Expr := #[]
  /-- `none` outside of a path. -/
  found : Option (IO.Ref Found) := none
  deriving Inhabited

initialize extension : EnvExtension Known ← registerEnvExtension (pure {}) (asyncMode := .local)

def known : CoreM Known := return extension.getState (← getEnv)
def replace (k : Known) : CoreM Unit := modifyEnv (extension.setState · k)

/-- Gives a path its own store. Attempts take back what they add to the environment, so the store must be there before
the first of them. -/
def enter : CoreM Unit := do replace {found := some (← IO.mkRef {})}

/-- Forgets the comparisons and the order of the unknowns. The values stay: they are tested before each use. -/
def restart : CoreM Unit := do
  let found := (← known).found
  if let some r := found then r.modify ({· with barren := false})
  replace {found}

/-- The store of the path. Without a path there is a new one, which lasts as long as the present attempt. -/
def store : CoreM (IO.Ref Found) := do
  let k ← known
  if let some r := k.found then return r
  let r ← IO.mkRef {}
  replace {k with found := some r}
  return r

/-- How many hard questions this path has asked. -/
def hard : CoreM Nat := do
  let some store := (← known).found | return 0
  return (← store.get).hard.size

/-- Whether the path has reached the limit of such questions. -/
def tired : CoreM Bool := do
  let most := Verify.hence.core.questions.get (← getOptions)
  return 0 < most && most ≤ (← hard)

end Hence.Core.Tactic.Undecided
