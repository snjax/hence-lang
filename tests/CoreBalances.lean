import Hence.Theory

/-! `h.gain` believes the token. Here the token is ours, so it is proved: what a group gains is what the calls of the contract have done to
its balances. -/
open Hence.Core Hence.Core.Spec
hence_import Token from "../examples/fixed/Token.hence"
hence_import LP from "../examples/core/CurveLP.hence"
hence_import Vault from "core/theorems/TokenVault.hence"
hence_import Pool from "../examples/core/ThreePool.hence"
hence_together Both with vault : Vault, coin : Token
hence_together Shares with pool : Pool, lp : LP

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

/-- The same from the source of the vault alone: `gain` counts every call in it. -/
theorem gain_listed (h : Both) (real : h.coin.me ≠ ether) (G : Group) :
    h.vault.gain G h.coin.me = caused (fun s => (holding (h.vault.outside G).eraseDups (Token.view s).Account_balance : Int))
      (·.ctx.sender = h.vault.me) h.coin.first.state h.coin.calls :=
  h.gain_counts (i := .vault) (j := .coin) (by decide) token real (by native_decide) (by native_decide) G

/-- The pool also mints and burns. The report has to name exactly these calls. -/
example : (uncounted Pool.spec).map (fun a => (a.line,a.sig.name)) = [(156,"mint"),(171,"burnFrom"),(194,"burnFrom"),(231,"burnFrom")] := by native_decide

/-! What the report has to name, for contracts whose gain is not what it seems. -/
hence_import Printer from "core/theorems/words/Printer.hence"
hence_import Allowance from "core/theorems/words/Allowance.hence"
hence_import Gallery from "core/theorems/words/Gallery.hence"
hence_import Swapper from "core/theorems/words/Swapper.hence"
hence_import OwnCall from "core/theorems/words/OwnCall.hence"
def found (p : Hence.Core.Spec) (token : String) := (gaps p token).map fun x => (x.within,x.line,x.gap)
example : found Printer.spec "coin" = [("print",8,.call "mint" (some "coin"))] := by native_decide
example : found Allowance.spec "coin" = [("grant",13,.call "approve" (some "coin"))] := by native_decide
example : found Gallery.spec "pictures" = [10,11,12].map fun n => ("trade",n,.call "transferFrom" (some "pictures")) := by native_decide
example : found Swapper.spec "coin" = [("leave",16,.changes)] := by native_decide
example : found OwnCall.spec "coin" = [("take",15,.call "give" (some "me")),("take",15,.itself "give")] := by native_decide
example : found LP.spec "x" = [("transfer",69,.offers "transfer"),("transferFrom",84,.offers "transferFrom")] := by native_decide
hence_import OtherShare from "core/theorems/words/OtherShare.hence"
hence_import MovingShare from "core/theorems/words/MovingShare.hence"
example : found OtherShare.spec "coin" = [] := by native_decide
example : found OtherShare.spec "share" = [("buy",18,.call "mint" (some "share"))] := by native_decide
example : found MovingShare.spec "coin" = [("buy",22,.call "mint" (some "share"))] := by native_decide
example : found Vault.spec "asset" = [] := by native_decide
/-! Tokens in a table. `ats` are the keys that a statement can mean. -/
hence_import TriShare from "core/theorems/words/TriShare.hence"
hence_import TwoOfThree from "core/theorems/words/TwoOfThree.hence"
hence_import InnerShare from "core/theorems/words/InnerShare.hence"
def foundAt (p : Hence.Core.Spec) (token : String) (ats : List (List Nat)) := (gaps p token ats).map fun x => (x.gap)
example : foundAt TriShare.spec "token" [[0],[1],[2]] = [] := by native_decide
-- Without a list of the keys, or with one that the enumeration does not have, nothing is known.
example : foundAt TriShare.spec "token" [] = [.call "mint" (some "shares")] ∧ foundAt TriShare.spec "token" [[3]] = [.call "mint" (some "shares")] := by native_decide
example : foundAt TriShare.spec "shares" [[]] = [.call "mint" (some "shares")] := by native_decide
example : foundAt TwoOfThree.spec "token" [[0],[1]] = [] ∧ foundAt TwoOfThree.spec "token" [[2]] = [.call "mint" (some "shares")] ∧
  foundAt TwoOfThree.spec "token" [[0],[1],[2]] = [.call "mint" (some "shares")] := by native_decide
example : foundAt InnerShare.spec "token" [[0]] = [] ∧ foundAt InnerShare.spec "token" [[1]] = [.call "mint" (some "token")] := by native_decide
-- The other way round: the table asks for `mint`, and the token stands in a field of its own.
hence_import TableShare from "core/theorems/words/TableShare.hence"
hence_import TableHalf from "core/theorems/words/TableHalf.hence"
example : found TableShare.spec "coin" = [] ∧ found TableHalf.spec "coin" = [("follow",23,.call "mint" (some "share")),("any",27,.call "mint" (some "share"))] := by native_decide
-- The name alone is not enough, a view may have any name, and what is not on the list is not counted.
example : ({name := "transfer", inputs := [{name := "to", ty := .address, wire := .address},{name := "amount", ty := .uint, wire := .uint 256}], outputs := [], view := false} : Signature).counted = true := by native_decide
example : ({name := "transfer", inputs := [{name := "to", ty := .address, wire := .address},{name := "other", ty := .address, wire := .address}], outputs := [], view := false} : Signature).counted = false := by native_decide
example : ({name := "transferFrom", inputs := [{name := "from", ty := .address, wire := .address},{name := "to", ty := .address, wire := .address},
  {name := "id", ty := .uint, wire := .uint 256}], outputs := [], view := false} : Signature).counted = false := by native_decide
example : ({name := "approve", inputs := [{name := "to", ty := .address, wire := .address},{name := "amount", ty := .uint, wire := .uint 256}], outputs := [], view := false} : Signature).counted = false := by native_decide
example : ({name := "approve", inputs := [], outputs := [], view := true} : Signature).counted = true := by native_decide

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

/-! ### The change of real balances -/

/-- The engine finds the field that `balanceOf` answers with. A contract without `balanceOf` has none. -/
example (s : Token.State) : HasBalances.balance (p := Token.spec) s = s.Account_balance := rfl
example (s : LP.State) : HasBalances.balance (p := LP.spec) s = s.Provider_units := rfl
/-- error: failed to synthesize instance of type class
  Vault.spec.HasBalances

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : HasBalances Vault.spec := inferInstance

/-- A `transfer` that a stranger calls at the token, to the vault or to anybody, is an act of the others. -/
theorem strangers_count (h : Both) (G : Group) (c : Call) (there : (.coin,c) ∈ h.calls) (stranger : c.ctx.sender ∉ G) (person : c.ctx.sender ∉ h.family) :
    (.coin,c) ∈ h.others G := by simp_all [Together.others,Together.outside]

-- Alice sends a coin to the till and takes it out again. She has gained nothing: `gain` counts 1 and `balanceChange` counts 0.
hence_import Till from "core/theorems/words/Till.hence"
hence_together Shop with coins : Token, till : Till
example (h : Shop) (G : Group) : Int := h.balanceChange G .coins

/-- If only the vault calls the token, what a group gains there is the change of its balances. -/
theorem gain_balances (h : Both) (real : h.coin.me ≠ ether) (G : Group) (only_ : ∀ c ∈ h.coin.calls, c.ctx.sender = h.vault.me) :
    h.vault.gain (h.outside G) h.coin.me = h.balanceChange G .coin :=
  h.gain_is_balanceChange (i := .vault) (j := .coin) (by decide) token real (by asks_law) G only_

/-- And for two moments of one history. -/
example {h g : Both} (le : h ≤ g) (G : Group) : g.balanceChangeSince h G .coin = g.balanceChange G .coin - h.balanceChange G .coin :=
  Together.balanceChange_since le G .coin

hence_together Sale with shop : OtherShare, coin : Token
/-- Nothing is assumed about the contract but what its source says: `gaps` is empty, and the coin was this token at the start. It mints
    another token, and its invariant says that this is another one. -/
theorem sale (h : Sale) (coin : h.shop.start.coin = h.coin.me) (real : h.coin.me ≠ ether) (G : Group) :
    h.shop.gain G h.coin.me = caused (fun s => (holding (h.shop.outside G).eraseDups (Token.view s).Account_balance : Int))
      (·.ctx.sender = h.shop.me) h.coin.first.state h.coin.calls :=
  h.gain_without_gaps (i := .shop) (j := .coin) (by decide) token real (by native_decide) (token := "coin") (ats := [[]]) (by native_decide) (List.mem_singleton.mpr rfl) coin G

open Lean in
#eval show CoreM Unit from do
  for a in (← collectAxioms ``gain_true) ++ (← collectAxioms ``gain_all) ++ (← collectAxioms ``gain_listed) ++ (← collectAxioms ``gain_balances) ++ (← collectAxioms ``sale) do
    unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do throwError "{a}"

/-! An empty list of `gaps` is what the law of conservation asks for, also for a contract that lets others in while it waits. -/
/-- info: 'Hence.Core.Spec.Life.clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Life.clear
/-- info: 'Hence.Core.Spec.Life.clear_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Life.clear_any
example (h : Life TableShare.spec) (none_ : ∀ e ∈ h.entries, ∀ x ∈ e.acts, x.request.to ≠ some ether) : ∀ e ∈ h.entries, ∀ x ∈ e.acts, x.request.Clear h.now.coin :=
  h.clear (token := "coin") (ats := [[]]) (by native_decide) (List.mem_singleton.mpr rfl) (.inl rfl) none_
