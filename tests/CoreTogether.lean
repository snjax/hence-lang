import Hence.Theory

/-! Theorems about several contracts in one history, from their sources. -/
open Hence.Core

hence_import ThreePool as Pool from "../examples/core/ThreePool.hence"
hence_import CurveLP as LP from "../examples/core/CurveLP.hence"
hence_together Curve with pool : Pool, lp : LP

/-- Without a call of the pool the supply of its shares stays the same, if only the pool may mint and burn. -/
theorem supply_rests {h g : Curve} (later : h ≤ g) (mine : h.lp.now.issuer = h.pool.me)
    (quiet : ∀ d ∈ g.since h, d.1 ≠ .pool) : g.lp.now.shares = h.lp.now.shares := by
  refine ((Spec.Together.keeps later (W := fun i _ _ => i ≠ .pool) (Q := fun i _ => i ≠ .pool)
    (I := fun | .pool => fun _ => True | .lp => fun a : LP.State => a.issuer = h.pool.me ∧ a.shares = h.lp.now.shares) quiet ?_
    (fun | .pool => trivial | .lp => ⟨mine,rfl⟩)) .lp).2
  rintro (_ | _) a c m xs b va vb real self step w by_ old
  · exact absurd rfl w
  -- the pool makes no call, so nobody else can be the issuer
  have other : c.sender ≠ h.pool.me := fun e => by
    obtain ⟨j,q,s,n,-⟩ := by_ (e ▸ h.mem_family .pool)
    exact n (h.me_inj (s.symm.trans e))
  refine ⟨?_,fun _ _ => nofun⟩
  each_step step <;> simp_all

/-- The pool stays the only one that may mint and burn: it could hand this right on, but it never asks for that. -/
theorem issuer_stays {h g : Curve} (later : h ≤ g) (mine : h.lp.now.issuer = h.pool.me) : g.lp.now.issuer = h.pool.me := by
  refine (Spec.Together.keeps later (W := fun _ _ _ => True) (Q := fun i q => i = .pool → q.method ≠ "set_minter")
    (I := fun | .pool => fun _ => True | .lp => fun a : LP.State => a.issuer = h.pool.me) (fun _ _ => trivial) ?_
    (fun | .pool => trivial | .lp => mine)) .lp
  rintro (_ | _) a c m xs b va vb real self step - by_ old
  · refine ⟨trivial,?_⟩
    each_step step <;> simp [Spec.Request.method]
    all_goals native_decide
  · refine ⟨?_,fun _ _ => nofun⟩
    each_step step
    all_goals try (simp_all; done)
    -- `set_minter`: the caller is the issuer, so the pool, and that is what it never asks for
    obtain ⟨j,q,s,n,-,-,e⟩ := by_ ((‹c.sender = a.issuer›.trans old) ▸ h.mem_family .pool)
    exact absurd e (n (h.me_inj (s.symm.trans (‹c.sender = a.issuer›.trans old))))

/-! An unrelated pair: a vault, and a pool that trades its shares. -/
hence_import TradedVault as Vault from "core/theorems/TradedVault.hence"
hence_import ProductPool as Swap from "core/theorems/ProductPool.hence"
hence_together Market with vault : Vault, pool : Swap

/-- Prices written as fractions a / x ≤ b / y ≤ c / z, without division. -/
theorem cross_trans {a b c x y z : Nat} (pos : 0 < y) (h : a * y ≤ b * x) (k : b * z ≤ c * y) : a * z ≤ c * x := by
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc a * z * y = a * y * z := by ac_rfl
    _ ≤ b * x * z := Nat.mul_le_mul_right z h
    _ = b * z * x := by ac_rfl
    _ ≤ c * y * x := Nat.mul_le_mul_right x k
    _ = c * x * y := by ac_rfl

/-- Whoever takes `y` for `u` shares at the price rounded down leaves the price where it was, or higher. -/
theorem redeem_keeps {a x y u V : Nat} (h : y * (x + V) ≤ u * (a + 1)) (p : y ≤ a) (q : u ≤ x) :
    (a + 1) * (x - u + V) ≤ (a - y + 1) * (x + V) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le p
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  grind

/-- The price of a share of the vault, (assets + 1) / (supply + 10^6), never falls, whatever happens in the vault and in the pool. -/
theorem price_never_falls {h g : Market} (later : h ≤ g) :
    (h.vault.now.assets + 1) * (g.vault.now.supply + 10^6) ≤ (g.vault.now.assets + 1) * (h.vault.now.supply + 10^6) := by
  refine (Spec.Together.between later .vault).relates (R := fun a b : Vault.State => (a.assets + 1) * (b.supply + 10^6) ≤ (b.assets + 1) * (a.supply + 10^6))
    (fun _ _ => Nat.le_refl _) (fun a b d _ _ _ x y => ?_) ?_
  · exact cross_trans (Nat.add_pos_right _ (by decide)) x y
  · intro a c m xs b _ _ _ step
    each_step step <;> simp_all <;> first | grind | exact redeem_keeps (by assumption) (by assumption) (by assumption)

/-- If the vault is only called by the pool, its assets and its supply stay the same: the pool moves shares and nothing else. -/
theorem trades_leave_the_vault {h g : Market} (later : h ≤ g)
    (quiet : ∀ d ∈ g.since h, d.1 = .vault → d.2.ctx.sender = h.pool.me) :
    g.vault.now.assets = h.vault.now.assets ∧ g.vault.now.supply = h.vault.now.supply := by
  refine (Spec.Together.keeps later (W := fun i c _ => i = .vault → c.sender = h.pool.me)
    (Q := fun i q => i = .pool → q.method = "transfer" ∨ q.method = "transferFrom")
    (I := fun | .pool => fun _ => True | .vault => fun a : Vault.State => a.assets = h.vault.now.assets ∧ a.supply = h.vault.now.supply)
    quiet ?_ (fun | .pool => trivial | .vault => ⟨rfl,rfl⟩)) .vault
  rintro (_ | _) a c m xs b va vb real self step w by_ old
  · refine ⟨?_,fun _ _ => nofun⟩
    obtain ⟨j,q,s,n,-,-,e⟩ := by_ (w rfl ▸ h.mem_family .pool)
    have name := n (h.me_inj (s.symm.trans (w rfl)))
    rw [e] at name
    each_step step <;> simp_all
  · refine ⟨trivial,?_⟩
    each_step step <;> simp [Spec.Request.method]
    all_goals native_decide

/-! A contract that lets others in while it waits can be part of a common history. In it nobody comes in, which the report names as an
assumption for this contract. -/
hence_import Lender from "../examples/core/Lender.hence"
hence_together Loans with lender : Lender, pool : Swap
example (h : Loans) : h.lender.uninterrupted := h.uninterrupted .lender

open Lean in
#eval show CoreM Unit from do
  for t in [``supply_rests,``issuer_stays,``price_never_falls,``trades_leave_the_vault,``Spec.Together.gain_sum] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"

/-! What a caller reads depends on what it has declared itself. -/
section Hears
open Spec
private def word (w : Wire) (t : Ty := .uint) : Slot := {ty := t, wire := w}
private def asked (outs : List Slot) : Request := .call 1 0 {name := "m", inputs := [], outputs := outs, view := false} [] .abi
-- the same results
example : (asked [word (.uint 256),word .pair]).hears [word (.uint 256),word .pair] [7,2^256+3] = .returned [7,2^256+3] := by native_decide
-- It does not see what it does not expect, also an answer `false`.
example : (asked []).hears [word .bool] [0] = .returned [] := by native_decide
example : (asked [word (.uint 256)]).hears [word (.uint 256),word .bool] [5,1] = .returned [5] := by native_decide
-- Nothing is a yes where an acknowledgement is expected, and too few bytes anywhere else.
example : (asked [word .ack]).hears [] [] = .returned [1] := by native_decide
example : (asked [word .bool]).hears [] [] = .failed [] := by native_decide
example : (asked [word .ack]).hears [word .bool] [0] = .returned [0] := by native_decide
-- two words of one value read as two values
example : (asked [word (.uint 256),word (.uint 256)]).hears [word .pair] [2^256+3] = .returned [1,3] := by native_decide
-- A value that is too large for its type. The caller's flow then fails as at any malformed answer, and only old code goes on, with what the cut leaves.
private def old (outs : List Slot) : Request := .call 1 0 {name := "m", inputs := [], outputs := outs, view := false, wide := true} [] .abi
example : (asked [word (.uint 128)]).hears [word (.uint 256)] [2^128+5] = .returned [2^128+5] := by native_decide
example : (old [word (.uint 128)]).hears [word (.uint 256)] [2^128+5] = .returned [5] := by native_decide
example : (old [word .address,word .bool]).hears [word (.uint 256),word (.uint 256)] [2^160+7,2] = .returned [7,1] := by native_decide
example : (old [word (.uint 256)]).hears [word (.uint 256)] [2^255+5] = .returned [2^255+5] := by native_decide
-- Sources that agree, and one that expects more than the other one gives.
example : hearsAll Pool.spec LP.spec = true ∧ hearsAll LP.spec Pool.spec = true := by native_decide
end Hears
