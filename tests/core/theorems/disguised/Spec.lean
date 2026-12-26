import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
-- No source stands behind the specification that `idle` chooses. The report has to say so, as it does for `written`.
theorem idle : ∃ p : Spec, p.methods = [] := ⟨{Count.spec with methods := []},rfl⟩
theorem chosen (h : Life Count.spec) : (Classical.choose idle).methods = [] ∧ h.me = h.me := ⟨Classical.choose_spec idle,rfl⟩
theorem written (h : Life Count.spec) : ({Count.spec with methods := []} : Spec).methods = [] ∧ h.me = h.me := ⟨rfl,rfl⟩
