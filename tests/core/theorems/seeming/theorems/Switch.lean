import Hence.Theory
open Hence.Core Spec
hence_import Switch from "../Switch.hence"
def coin (s : Switch.State) : Address := if s.later = 0 then s.first else s.second
theorem one (h : Life Switch.spec) (G : Group) : h.now.later = 0 → h.gain G h.now.first ≤ 0 := by auto_hence
theorem two (h : Life Switch.spec) (G : Group) : h.gain G h.now.second ≤ 0 := by auto_hence
theorem of_a_word (h : Life Switch.spec) (G : Group) : h.gain G (coin h.now) ≤ 0 := by
  unfold coin; split
  · exact one h G ‹_›
  · exact two h G
