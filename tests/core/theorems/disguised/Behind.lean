import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
-- What `limit` says decides what `small` means. The report on `small` has to name it.
theorem limit : ∃ q : Nat → Prop, ∀ n, q n := ⟨fun _ => True,fun _ => trivial⟩
theorem small (h : Life Count.spec) : Classical.choose limit h.now.n := Classical.choose_spec limit _
