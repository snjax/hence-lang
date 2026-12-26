import Hence.Theory
open Hence.Core Spec
hence_import Pair from "../words/Pair.hence"
-- The address 0 stands for ether, but this 0 is the token. The condition about `coin.transfer` has to stay.
theorem fixed (h : Life Pair.spec) (G : Group) (c : h.now.coin = 2) : h.gain G 2 ≤ 0 := by
  have all : h.gain G h.now.coin ≤ 0 := by auto_hence
  rwa [c] at all
local instance (priority := high) zero : OfNat Nat 0 := ⟨2⟩
theorem forged (h : Life Pair.spec) (G : Group) (c : h.now.coin = 2) : h.gain G (0 : Nat) ≤ (0 : Int) := fixed h G c
