import Hence.Theory

/-! What a pool owes stays covered by its balances. ThreePool stands in one history with three of our tokens, and anybody calls all four.
Each reserve with the fees that nobody has collected yet is at most what the pool really holds of that coin. This is about the moments
between two calls from outside, and only about tokens with such a specification. -/
open Hence.Core Hence.Core.Spec Hence.Core.Theory
hence_import Token from "../examples/fixed/Token.hence"
hence_import Pool from "../examples/core/ThreePool.hence"
hence_together Four with pool : Pool, x : Token, y : Token, z : Token

theorem guards : Guards Token.spec Token.State.Account_balance (fun s k => ∀ x, s.limit k x = 0) ["transfer","transferFrom","balanceOf","allowance","totalSupply"] := by guards_law
theorem nothing_allowed (h : Life Token.spec) (k x : Nat) : h.start.limit k x = 0 := by
  have s := h.created
  cases s with | create s => open_step s of Token; simp [*]
theorem nothing_owed (h : Life Pool.spec) (k : Nat) : h.start.reserve k = 0 ∧ h.start.accrued k = 0 := by
  have s := h.created
  cases s with | create s => open_step s of Pool; simp [*]
/-- What the pool knows of its coins. -/
structure Coins (h : Four) : Prop where
  x : h.pool.start.token 0 = h.x.me
  y : h.pool.start.token 1 = h.y.me
  z : h.pool.start.token 2 = h.z.me
  shares : ∀ i, i ≠ .pool → h.pool.start.shares ≠ Together.me h i
theorem first_call (me coin : Nat) : ∀ a c m xs b, Pool.Valid a → Pool.Valid b → Pool.Step a c m xs b → c.self = me → c.sender ≠ me →
    a.token 0 = coin ∧ a.token 1 ≠ coin ∧ a.token 2 ≠ coin ∧ a.shares ≠ coin →
    (b.token 0 = coin ∧ b.token 1 ≠ coin ∧ b.token 2 ≠ coin ∧ b.shares ≠ coin) ∧
    (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ ["transfer","transferFrom","balanceOf","allowance","totalSupply"] ∧ x.request.Named) ∧
    ((b.reserve 0 + b.accrued 0 : Nat) : Int) ≤ (a.reserve 0 + a.accrued 0 : Nat) + (xs.map fun x => Request.gets me coin (x.request,x.reply)).sum := by
  covers_law
theorem first_coin (h : Four) (c : Coins h) : h.pool.now.reserve 0 + h.pool.now.accrued 0 ≤ h.x.now.Account_balance h.pool.me := by
  have apart {i : Four.Who} (ne : i ≠ .x) : Together.me h i ≠ Together.me h .x := fun e => ne (h.me_inj e)
  have zero := nothing_owed h.pool 0
  have := h.covered (i := .pool) (j := .x) (by decide) guards (J := fun a => a.token 0 = h.x.me ∧ a.token 1 ≠ h.x.me ∧ a.token 2 ≠ h.x.me ∧ a.shares ≠ h.x.me)
    (owes := fun a => (a.reserve 0 + a.accrued 0 : Nat)) (first_call _ _) (nothing_allowed _ _)
    ⟨c.x,fun e => apart (i := .y) nofun (c.y.symm.trans e),fun e => apart (i := .z) nofun (c.z.symm.trans e),c.shares .x nofun⟩
    (by show ((h.pool.start.reserve 0 + h.pool.start.accrued 0 : Nat) : Int) ≤ _; rw [zero.1,zero.2]; exact Int.natCast_nonneg _)
  exact Int.ofNat_le.mp this
theorem second_call (me coin : Nat) : ∀ a c m xs b, Pool.Valid a → Pool.Valid b → Pool.Step a c m xs b → c.self = me → c.sender ≠ me →
    a.token 1 = coin ∧ a.token 0 ≠ coin ∧ a.token 2 ≠ coin ∧ a.shares ≠ coin →
    (b.token 1 = coin ∧ b.token 0 ≠ coin ∧ b.token 2 ≠ coin ∧ b.shares ≠ coin) ∧
    (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ ["transfer","transferFrom","balanceOf","allowance","totalSupply"] ∧ x.request.Named) ∧
    ((b.reserve 1 + b.accrued 1 : Nat) : Int) ≤ (a.reserve 1 + a.accrued 1 : Nat) + (xs.map fun x => Request.gets me coin (x.request,x.reply)).sum := by
  covers_law
theorem second_coin (h : Four) (c : Coins h) : h.pool.now.reserve 1 + h.pool.now.accrued 1 ≤ h.y.now.Account_balance h.pool.me := by
  have apart {i : Four.Who} (ne : i ≠ .y) : Together.me h i ≠ Together.me h .y := fun e => ne (h.me_inj e)
  have zero := nothing_owed h.pool 1
  have := h.covered (i := .pool) (j := .y) (by decide) guards (J := fun a => a.token 1 = h.y.me ∧ a.token 0 ≠ h.y.me ∧ a.token 2 ≠ h.y.me ∧ a.shares ≠ h.y.me)
    (owes := fun a => (a.reserve 1 + a.accrued 1 : Nat)) (second_call _ _) (nothing_allowed _ _)
    ⟨c.y,fun e => apart (i := .x) nofun (c.x.symm.trans e),fun e => apart (i := .z) nofun (c.z.symm.trans e),c.shares .y nofun⟩
    (by show ((h.pool.start.reserve 1 + h.pool.start.accrued 1 : Nat) : Int) ≤ _; rw [zero.1,zero.2]; exact Int.natCast_nonneg _)
  exact Int.ofNat_le.mp this
theorem third_call (me coin : Nat) : ∀ a c m xs b, Pool.Valid a → Pool.Valid b → Pool.Step a c m xs b → c.self = me → c.sender ≠ me →
    a.token 2 = coin ∧ a.token 0 ≠ coin ∧ a.token 1 ≠ coin ∧ a.shares ≠ coin →
    (b.token 2 = coin ∧ b.token 0 ≠ coin ∧ b.token 1 ≠ coin ∧ b.shares ≠ coin) ∧
    (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ ["transfer","transferFrom","balanceOf","allowance","totalSupply"] ∧ x.request.Named) ∧
    ((b.reserve 2 + b.accrued 2 : Nat) : Int) ≤ (a.reserve 2 + a.accrued 2 : Nat) + (xs.map fun x => Request.gets me coin (x.request,x.reply)).sum := by
  covers_law
theorem third_coin (h : Four) (c : Coins h) : h.pool.now.reserve 2 + h.pool.now.accrued 2 ≤ h.z.now.Account_balance h.pool.me := by
  have apart {i : Four.Who} (ne : i ≠ .z) : Together.me h i ≠ Together.me h .z := fun e => ne (h.me_inj e)
  have zero := nothing_owed h.pool 2
  have := h.covered (i := .pool) (j := .z) (by decide) guards (J := fun a => a.token 2 = h.z.me ∧ a.token 0 ≠ h.z.me ∧ a.token 1 ≠ h.z.me ∧ a.shares ≠ h.z.me)
    (owes := fun a => (a.reserve 2 + a.accrued 2 : Nat)) (third_call _ _) (nothing_allowed _ _)
    ⟨c.z,fun e => apart (i := .x) nofun (c.x.symm.trans e),fun e => apart (i := .y) nofun (c.y.symm.trans e),c.shares .z nofun⟩
    (by show ((h.pool.start.reserve 2 + h.pool.start.accrued 2 : Nat) : Int) ≤ _; rw [zero.1,zero.2]; exact Int.natCast_nonneg _)
  exact Int.ofNat_le.mp this

/-- Collecting the fees leaves the reserves alone. -/
theorem fees_only {a c xs b} (s : Pool.Step a c "withdraw_admin_fees" xs b) : ∀ k, b.reserve k = a.reserve k := by
  each_step s
  all_goals assumption

/-! Without the premise that nobody may take from it, `transferFrom` lowers the balance of somebody else. -/
/-- error: not proved for this token
transferFrom: could not show that only the owner lowers a balance -/
#guard_msgs in
example : Guards Token.spec Token.State.Account_balance (fun _ _ => True) ["transfer"] := by guards_law

open Lean in
#eval show CoreM Unit from do
  for t in [``first_coin,``second_coin,``third_coin,``fees_only] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do throwError "{t} rests on {a}"
