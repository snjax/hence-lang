import Hence.Theory

/-! What a contract owes stays covered by its balance at a token, whoever calls the two. This box keeps no record of its fees: the owner
may take whatever it holds above its reserve. The proof needs what `balanceOf` answers. -/
open Hence.Core Hence.Core.Spec Hence.Core.Theory
hence_import Token from "../examples/fixed/Token.hence"
hence_import Skimmer from "core/theorems/ordinary/Skimmer.hence"
hence_import Greedy from "core/theorems/ordinary/Greedy.hence"
hence_import Collector from "core/theorems/ordinary/Collector.hence"
hence_import CollectorOver from "core/theorems/ordinary/CollectorOver.hence"
hence_together Two with box : Skimmer, coin : Token

theorem guards : Guards Token.spec Token.State.Account_balance (fun s k => ∀ x, s.limit k x = 0) ["transfer","transferFrom","balanceOf","allowance","totalSupply"] := by guards_law
theorem nothing_allowed (h : Life Token.spec) (k x : Nat) : h.start.limit k x = 0 := by
  have s := h.created
  cases s with | create s => open_step s of Token; simp [*]
theorem one_call (me coin : Nat) : ∀ a c m xs b, Skimmer.Valid a → Skimmer.Valid b → Skimmer.Step a c m xs b → c.self = me → c.sender ≠ me → a.coin = coin →
    b.coin = coin ∧ (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ ["transfer","transferFrom","balanceOf","allowance","totalSupply"] ∧ x.request.Named) ∧
    ∀ n m : Nat, Ledger me coin (xs.map fun x => (x.request,x.reply)) n m → (a.reserve : Int) ≤ n → (b.reserve : Int) ≤ m := by covers_law
theorem nothing_owed (h : Life Skimmer.spec) : h.start.reserve = 0 := by
  have s := h.created
  cases s with | create s => open_step s of Skimmer; simp [*]
theorem reserve_covered (h : Two) (own : h.box.start.coin = h.coin.me) : h.box.now.reserve ≤ h.coin.now.Account_balance h.box.me := by
  have := h.covered (i := .box) (j := .coin) (by decide) guards (J := fun a => a.coin = h.coin.me) (owes := fun a => (a.reserve : Int))
    (one_call _ _) (nothing_allowed _ _) own (by show ((h.box.start.reserve : Nat) : Int) ≤ _; rw [nothing_owed h.box]; exact Int.natCast_nonneg _)
  exact Int.ofNat_le.mp this

/-! One unit more is too much. -/
/-- error: not shown
collect: could not show that it brings in what it adds to the debt -/
#guard_msgs in
example (me coin : Nat) : ∀ a c m xs b, Greedy.Valid a → Greedy.Valid b → Greedy.Step a c m xs b → c.self = me → c.sender ≠ me → a.coin = coin →
    b.coin = coin ∧ (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ ["transfer","transferFrom","balanceOf","allowance","totalSupply"] ∧ x.request.Named) ∧
    ∀ n m : Nat, Ledger me coin (xs.map fun x => (x.request,x.reply)) n m → (a.reserve : Int) ≤ n → (b.reserve : Int) ≤ m := by covers_law

/-! With two coins the proof needs that they differ. The invariant of the source says so, and the statement need not repeat it. -/
theorem of_two (me coin : Nat) : ∀ a c m xs b, Collector.Valid a → Collector.Valid b → Collector.Step a c m xs b → c.self = me → c.sender ≠ me → a.coin = coin →
    b.coin = coin ∧ (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ ["transfer","transferFrom","balanceOf","allowance","totalSupply"] ∧ x.request.Named) ∧
    ∀ n m : Nat, Ledger me coin (xs.map fun x => (x.request,x.reply)) n m → (a.owed : Int) ≤ n → (b.owed : Int) ≤ m := by covers_law
/-- error: not shown
collect: could not show that it brings in what it adds to the debt -/
#guard_msgs in
example (me coin : Nat) : ∀ a c m xs b, CollectorOver.Valid a → CollectorOver.Valid b → CollectorOver.Step a c m xs b → c.self = me → c.sender ≠ me → a.coin = coin →
    b.coin = coin ∧ (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ ["transfer","transferFrom","balanceOf","allowance","totalSupply"] ∧ x.request.Named) ∧
    ∀ n m : Nat, Ledger me coin (xs.map fun x => (x.request,x.reply)) n m → (a.owed : Int) ≤ n → (b.owed : Int) ≤ m := by covers_law

/-! Without the premise that nobody may take from it, `transferFrom` lowers the balance of somebody else. -/
/-- error: not proved for this token
transferFrom: could not show that only the owner lowers a balance -/
#guard_msgs in
example : Guards Token.spec Token.State.Account_balance (fun _ _ => True) ["transfer"] := by guards_law

open Lean in
#eval show CoreM Unit from do
  for a in (← collectAxioms ``reserve_covered) ++ (← collectAxioms ``of_two) do
    unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do throwError "{a}"
