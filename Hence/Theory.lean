import Hence.Core.Theory.Import
import Hence.Core.Theory.Lives
import Hence.Core.Theory.Tactic
import Hence.Core.Theory.Vaults
import Hence.Core.Theory.Level
import Hence.Core.Theory.Step

/-!
All that a file with theorems about specifications imports. `hence theorem`
checks such files. `hence_import Pool from "../Pool.hence"` reads a source, and a
theorem about `h : Life Pool.spec` is one about every contract with this
specification, from its creation to any later moment.
-/
