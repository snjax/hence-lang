import Hence.Theory
open Hence.Core Spec
hence_import Count from "older/Count.hence"
-- An old copy of the contract stands in another folder. Every other file here speaks about Count.hence, where this is false.
-- The report has to say which source this Count is, also if the package of the other one is given.
theorem small (h : Life Count.spec) : h.now.n ≤ 5 := by auto_hence
