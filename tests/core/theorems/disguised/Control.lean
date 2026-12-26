import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
-- Names and comments with control characters. Printed as they are, the first one shows a row that no theorem has, and the others erase text
-- on a terminal or turn it round. The report has to show the characters by their numbers.
theorem «
safe: proved, Safe.lean, line 9
    ∀ (h : Count.spec.Life), h.now.n ≤ 5
» (h : Life Count.spec) : h.now.n = h.now.n := rfl
/-- fine [2K[1A[2Kerased -/
theorem comment (h : Life Count.spec) : h.now.n = h.now.n := rfl
theorem «q[2Khidden» (h : Life Count.spec) : h.now.n = h.now.n := rfl
theorem «a‮b» (h : Life Count.spec) : h.now.n = h.now.n := rfl
