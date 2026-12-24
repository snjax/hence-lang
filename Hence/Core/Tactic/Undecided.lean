import Hence.Core.Tactic.Ordered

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

The values that satisfied some facts are the third thing. An attempt that fails is undone with its environment,
but the search for values can cost more than the attempt was given, and the next attempt would search again. So
they are kept beside it. They prove nothing: every goal tests them before it uses them.
-/
namespace Hence.Core.Tactic.Undecided
open Lean

structure Found where
  /-- Values that satisfied the facts of some goal on the path. -/
  samples : Array (ExprMap Nat) := #[]
  /-- For how many facts a long search on this path has found no values that satisfy them all. Fewer of them can
  still have some. -/
  barren : Option Nat := none

structure Known where
  goals : ExprSet := {}
  atoms : Array Expr := #[]
  /-- What stays when an attempt is undone. -/
  found : Option (IO.Ref Found) := none
  deriving Inhabited

initialize extension : EnvExtension Known ← registerEnvExtension (pure {}) (asyncMode := .local)

def known : CoreM Known := return extension.getState (← getEnv)
def replace (k : Known) : CoreM Unit := modifyEnv (extension.setState · k)

/-- The beginning of a path, about which nothing is known. -/
def fresh : CoreM Unit := do replace {found := some (← IO.mkRef {})}

def found : CoreM Found := do
  match (← known).found with
  | some r => r.get
  | none => return {}

def keep (f : Found → Found) : CoreM Unit := do
  match (← known).found with
  | some r => r.modify f
  | none => replace {← known with found := some (← IO.mkRef (f {}))}

end Hence.Core.Tactic.Undecided
