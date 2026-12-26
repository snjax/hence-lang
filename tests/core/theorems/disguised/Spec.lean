import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
-- No source stands behind these specifications. The report has to say so for each theorem, as it does for `written`.
theorem idle : ∃ p : Spec, p.methods = [] := ⟨{Count.spec with methods := []},rfl⟩
theorem some_ : Nonempty {p : Spec // p.methods = []} := ⟨⟨{Count.spec with methods := []},rfl⟩⟩
theorem written (h : Life Count.spec) : ({Count.spec with methods := []} : Spec).methods = [] ∧ h.me = h.me := ⟨rfl,rfl⟩
theorem chosen (h : Life Count.spec) : (Classical.choose idle).methods = [] ∧ h.me = h.me := ⟨Classical.choose_spec idle,rfl⟩
theorem byChoice (h : Life Count.spec) : (Classical.choice some_).val.methods = [] ∧ h.me = h.me := ⟨(Classical.choice some_).property,rfl⟩
theorem byEpsilon (h : Life Count.spec) : (Classical.epsilon (h := ⟨Count.spec⟩) fun p : Spec => p.methods = []).methods = [] ∧ h.me = h.me :=
  ⟨Classical.epsilon_spec (p := fun p : Spec => p.methods = []) ⟨{Count.spec with methods := []},rfl⟩,rfl⟩
-- This one speaks about no source at all. It has a condition, since nothing can be searched for a specification that cannot be computed.
theorem alone (h : Life (Classical.choose idle)) : h.me = h.me := rfl
