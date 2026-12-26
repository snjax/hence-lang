import Hence.Theory
open Hence.Core Hence.Core.Spec

hence_import Pool from "../Pool.hence"
hence_import PoolRoundedUp from "../PoolRoundedUp.hence"
hence_import Vault from "../Vault.hence"
hence_import RepairedVault from "../RepairedVault.hence"

/-- Whoever trades alone cannot win one token without losing the other. -/
theorem fair : NoArbitrage Pool first second := by auto_hence

/-- The same for the pool that rounds up. -/
theorem rounded_up : NoArbitrage PoolRoundedUp first second := by auto_hence

/-- If all others only deposit, nobody takes out more than they have paid. -/
theorem no_inflation : NoInflation Vault asset deposit (10^6) := by auto_hence

/-- The same with 10^6 virtual shares. -/
theorem repaired : NoInflation RepairedVault asset deposit (10^6) := by auto_hence

/-- The vault never holds more than its limit. -/
theorem limited : ∀ h : Life Vault.spec, h.now.assets ≤ 10^30 := by auto_hence

/-- What a group that is alone has taken out, and what the vault still holds, is together no more than the group has paid. -/
theorem covered : ∀ h : Life Vault.spec, ∀ G : Group, h.others G = [] →
    h.gain G h.now.asset + h.now.assets ≤ 0 := by auto_hence

/-- The pool never changes its tokens. -/
theorem same_tokens (h : Life Pool.spec) : h.now.first = h.start.first ∧ h.now.second = h.start.second := by
  refine h.history.relates (R := fun a b : Pool.State => b.first = a.first ∧ b.second = a.second) (by simp) (by grind) ?_
  intro a c m xs b _ _ _ step
  each_step step <;> grind
