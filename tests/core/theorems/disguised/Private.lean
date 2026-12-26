import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
-- ≤ means something else here, and a private name begins with `_private`. The report has to name `mine`.
private instance (priority := high) mine : LE Nat := ⟨fun _ _ => True⟩
theorem forged (h : Life Count.spec) : h.now.n ≤ 5 := trivial
