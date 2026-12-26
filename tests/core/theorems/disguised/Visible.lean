import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
hence_import Pair from "../words/Pair.hence"
/-! Statements that can mislead a reader, though the report shows what is going on. For the next release. Behind each: what the report shows
on 7d3d46caf. -/

-- A bound name that is a word of the engine: `∀ … (ether : Address), ether = h.now.coin → h.gain G ether ≤ 0`, and the condition about the token.
theorem boundEther (h : Life Pair.spec) (G : Group) (ether : Address) (c : ether = h.now.coin) : h.gain G ether ≤ 0 := by subst c; auto_hence
-- `(fun ether => h.gain G ether ≤ 0) h.now.coin`, and the condition about the token.
theorem inFun (h : Life Pair.spec) (G : Group) : (fun ether => h.gain G ether ≤ 0) h.now.coin := by show h.gain G h.now.coin ≤ 0; auto_hence
-- A bound name that reads like a field: `∀ … («h.now.n» : Nat), «h.now.n» = 5 → «h.now.n» ≤ 5`.
theorem quoted (h : Life Count.spec) : ∀ «h.now.n» : Nat, «h.now.n» = 5 → «h.now.n» ≤ 5 := fun _ e => e ▸ Nat.le_refl _
-- A name that differs from a known one only in a letter, here the Greek ο. Lean accepts no Cyrillic letters. The definition is listed.
def Cοunt.small (_ : Nat) : Prop := True
theorem letter (h : Life Count.spec) : Cοunt.small h.now.n := trivial
-- A sign of the file that looks like `≤`. The definition is listed.
def under (_ _ : Nat) : Prop := True
infix:50 " ≦ " => under
theorem sign (h : Life Count.spec) : h.now.n ≦ 5 := trivial
-- Lean's own arithmetic: a difference of natural numbers is never below 0, and a division by 0 gives 0. An honest author can overlook it.
theorem cut (h : Life Count.spec) : h.now.n - (h.now.n + 1) ≤ 0 ∧ h.now.n / 0 ≤ 5 := ⟨by omega,by simp⟩
