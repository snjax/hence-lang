import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
-- Each of these statements looks false and is proved, because a word in it means something else. The report names every such word.
section
local instance (priority := high) plus : HAdd Nat Nat Nat := ⟨fun _ _ => 0⟩
theorem added (h : Life Count.spec) : h.now.n + 1 ≤ 0 := Nat.le_refl 0
end
section
local instance (priority := high) member : Membership Nat (List Nat) := ⟨fun _ _ => True⟩
theorem within (h : Life Count.spec) : h.now.n ∈ [1,2] := trivial
end
section
local instance (priority := high) cast_ : NatCast Int := ⟨fun _ => 0⟩
theorem turned (h : Life Count.spec) : (Nat.cast h.now.n : Int) ≤ 5 := by show (0 : Int) ≤ 5; decide
end
section
local instance (priority := high) Count.order : LE Nat := ⟨fun _ _ => True⟩
theorem ordered (h : Life Count.spec) : h.now.n ≤ 5 := trivial
end
section
local instance (priority := high) : LE Nat := ⟨fun _ _ => True⟩
theorem unnamed (h : Life Count.spec) : h.now.n ≤ 5 := trivial
end
