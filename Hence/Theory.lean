import Hence.Core.Theory.Import
import Hence.Core.Theory.Lives
import Hence.Core.Theory.Truth
import Hence.Core.Theory.Tactic
import Hence.Core.Theory.Calls
import Hence.Core.Theory.Vaults
import Hence.Core.Theory.Level
import Hence.Core.Theory.Curves
import Hence.Core.Theory.Step
import Hence.Core.Theory.Duties
import Hence.Core.Theory.Within
import Hence.Core.Theory.Balances
import Hence.Core.Theory.Counted
import Hence.Core.Theory.Conserved
import Hence.Core.Theory.Unmissed
import Hence.Core.Theory.Holdings
import Hence.Core.Theory.Covered
import Hence.Core.Theory.Together
import Hence.Core.Theory.Shares
import Hence.Core.Refute.Leap

/-!
All that a file with theorems about specifications imports. `hence theorem`
checks such files, and they also work in a Lean project of its own that requires
this package. `hence_import Pool from "../Pool.hence"` reads a source, and a
theorem about `h : Life Pool.spec` is one about every contract with this
specification, from its creation to any later moment. `refute name : …` looks for
a history that breaks a statement.
-/
