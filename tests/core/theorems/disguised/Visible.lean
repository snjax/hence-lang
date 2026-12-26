import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
hence_import Pair from "../words/Pair.hence"
/-! Statements that can mislead a reader, though the report shows what is going on. For the next release. Behind each: what the report shows
on 874b9ee0a. -/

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
-- The report prints `under h.now.n 5` in place of the sign.
infix:50 " ≦ " => under
theorem sign (h : Life Count.spec) : h.now.n ≦ 5 := trivial
-- Lean's own arithmetic: a difference of natural numbers is never below 0, and a division by 0 gives 0. An honest author can overlook it.
theorem cut (h : Life Count.spec) : h.now.n - (h.now.n + 1) ≤ 0 ∧ h.now.n / 0 ≤ 5 := ⟨by omega,by simp⟩
-- A private word with a name like a field of the import: `Count.State.m h.now ≤ 0`. The definition is listed.
private def Count.State.m (_ : Count.State) : Nat := 0
theorem field (h : Life Count.spec) : h.now.m ≤ 0 := Nat.le_refl 0
-- A class of the file with a name like one of the engine: `_root_.Fine h.now.n`, listed as "a definition of this project and not Hence.Core.Spec.Fine".
class Fine (n : Nat) : Prop where
  le : True
instance (n : Nat) : Fine n := ⟨trivial⟩
theorem classed (h : Life Count.spec) : Fine h.now.n := inferInstance
-- An instance with a gap gets a row that says "It does not stand in the text", but it does.
instance gap : Nonempty (∀ h : Life Count.spec, h.now.n ≤ 5) := ⟨by sorry⟩
-- Neither of these gets a row, and nothing says that they have a gap.
def held (h : Life Count.spec) : h.now.n ≤ 5 := by sorry
example (h : Life Count.spec) : h.now.n ≤ 5 := by sorry
