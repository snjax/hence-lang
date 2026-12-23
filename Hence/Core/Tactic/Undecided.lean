import Lean

/-!
Comparisons that a path could not decide.

Whether a word of a longer number is zero can be true and still not follow from the bounds of its parts.
Every goal of a path would ask this again for every fact, with the same facts at hand. What stayed open
while the facts of the path were normalized is kept here, and the first attempts at a goal pass over it.
Only the time of an attempt depends on this: a comparison in the list is never taken as false.

The list belongs to the environment, so paths that are proved at the same time do not see each other's.
-/
namespace Hence.Core.Tactic.Undecided
open Lean

initialize extension : EnvExtension (Std.HashSet Expr) ← registerEnvExtension (pure {}) (asyncMode := .local)

def list : CoreM (Std.HashSet Expr) := return extension.getState (← getEnv)
def replace (goals : Std.HashSet Expr) : CoreM Unit := modifyEnv (extension.setState · goals)

end Hence.Core.Tactic.Undecided
