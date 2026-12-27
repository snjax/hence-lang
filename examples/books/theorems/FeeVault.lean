import Hence.Theory
open Hence.Core Hence.Core.Spec

hence_import FeeVault from "../FeeVault.hence"

/-- What a group that is alone has taken out, and what the books still have, is together no more than the group has paid. -/
theorem covered : ∀ h : Life FeeVault.spec, ∀ G : Group, h.others G = [] →
    h.gain G h.now.coin + h.now.pot + h.now.fees ≤ 0 := by auto_hence
