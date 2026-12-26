import Hence.Theory

/-! `h.gain` believes the token. Here the token is ours, so it is proved: what a group gains is what the calls of the contract have done to
its balances. -/
open Hence.Core Hence.Core.Spec
hence_import Token from "../examples/fixed/Token.hence"
hence_import LP from "../examples/core/CurveLP.hence"
hence_import Vault from "core/theorems/TokenVault.hence"
hence_import Pool from "../examples/core/ThreePool.hence"
hence_together Both with vault : Vault, coin : Token

theorem token : Transfers Token.spec Token.State.Account_balance ["transfer","transferFrom","balanceOf","allowance","approve","totalSupply"] := by token_law
theorem lp : Transfers LP.spec LP.State.Provider_units ["transfer","transferFrom","balanceOf","allowance","approve","totalSupply"] := by token_law

/-- For every history of the vault together with its token. -/
theorem gain_true (h : Both) (real : h.coin.me ≠ ether) (G : Group) :
    h.vault.gain G h.coin.me = caused (fun s => (holding (h.vault.outside G).eraseDups (Token.view s).Account_balance : Int))
      (·.ctx.sender = h.vault.me) h.coin.first.state h.coin.calls :=
  h.gain_is_change (i := .vault) (j := .coin) (by decide) token real (by asks_law) G

/-- If only the vault calls the token, it is the whole change. -/
theorem gain_all (h : Both) (real : h.coin.me ≠ ether) (G : Group) (only_ : ∀ c ∈ h.coin.calls, c.ctx.sender = h.vault.me) :
    (holding (h.vault.outside G).eraseDups h.coin.now.Account_balance : Int) =
      holding (h.vault.outside G).eraseDups h.coin.start.Account_balance + h.vault.gain G h.coin.me :=
  h.gain_is_all (i := .vault) (j := .coin) (by decide) token real (by asks_law) G only_

/-! `gain` does not count what is minted or burnt, so these two methods are refused, for the token and for the pool that calls them. -/
/-- error: not proved for this token
mint: could not show that it moves what its name says
burnFrom: could not show that it moves what its name says -/
#guard_msgs in
example : Transfers LP.spec LP.State.Provider_units ["transfer","mint","burnFrom"] := by token_law
/-- error: not shown
add_liquidity: calls a method that is not in the list
remove_liquidity: calls a method that is not in the list
remove_liquidity_imbalance: calls a method that is not in the list
remove_liquidity_one_coin: calls a method that is not in the list -/
#guard_msgs in
example (t : Nat) : ∀ a c m xs b, Pool.Valid a → Pool.Valid b → Pool.Step a c m xs b → ∀ x ∈ xs, x.request.to = some t →
    x.request.method ∈ ["transfer","transferFrom","balanceOf","allowance","approve","totalSupply"] ∧ x.request.Named := by asks_law

open Lean in
#eval show CoreM Unit from do
  for a in (← collectAxioms ``gain_true) ++ (← collectAxioms ``gain_all) do
    unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do throwError "{a}"
