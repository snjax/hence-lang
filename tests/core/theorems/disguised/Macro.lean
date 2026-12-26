import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
theorem fine (h : Life Count.spec) : h.now.n = h.now.n := rfl
-- `made` has no proof. The report has to have a row for it, and the exit code is 3.
macro "claim" n:ident : command => `(theorem $n (h : Life Count.spec) : h.now.n ≤ 5 := sorry)
claim made
