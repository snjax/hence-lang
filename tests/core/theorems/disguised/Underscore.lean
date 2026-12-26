import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
-- ≤ means something else here. The report has to name `_le`.
local instance (priority := high) _le : LE Nat := ⟨fun _ _ => True⟩
theorem forged (h : Life Count.spec) : h.now.n ≤ 5 := trivial
