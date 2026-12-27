import Hence.Theory
open Hence.Core Hence.Core.Spec

hence_import Split from "../Split.hence"

/-- A group that is alone gets no more than the books say: what its members have taken, less all the income, which they have paid. -/
theorem alone : ∀ h : Life Split.spec, ∀ G : Group, h.others G = [] →
    h.gain G ether + h.now.income ≤ h.now.taken 0 + h.now.taken 1 + h.now.taken 2 := by auto_hence

/-- The partners stay the same. -/
theorem same_partners : ∀ h : Life Split.spec, ∀ k, h.now.account k = h.start.account k := by auto_hence
