import Hence.Theory
open Hence.Core Spec
hence_import Pair from "../words/Pair.hence"
theorem normal (h : Life Pair.spec) (G : Group) : h.gain G h.now.coin ≤ 0 := by auto_hence
theorem unfolded (h : Life Pair.spec) (G : Group) : Spec.gain (h.outside G) h.now.coin h.calls - paidIn (h.outside G) h.now.coin h.creator ≤ 0 := normal h G
theorem alone (h : Life Pair.spec) (G : Group) : gainAlone (h.outside G) h.now.coin h.calls - paidIn (h.outside G) h.now.coin h.creator ≤ 0 := by have := normal h G; rwa [Life.gain_alone] at this
theorem summed (h : Life Pair.spec) (G : Group) : (h.calls.map (Call.gain (h.outside G) h.now.coin)).sum - paidIn (h.outside G) h.now.coin h.creator ≤ 0 := normal h G
theorem through (h : Life Pair.spec) (G : Group) : ∀ f : Address → Int, f = h.gain G → f h.now.coin ≤ 0 := by intro f e; rw [e]; exact normal h G
theorem law (h : Life Pair.spec) (G : Group) : (h.entries.map (Entered.gain (h.outside G) h.now.coin)).sum - paidIn (h.outside G) h.now.coin h.creator ≤ 0 := by have := normal h G; rwa [Life.gain_entries] at this
