import Hence.Theory
open Hence.Core Spec
hence_import Switch from "../Switch.hence"
hence_import Money from "../Money.hence"
hence_together Three with switch : Switch, one : Money, two : Money
theorem first_ (h : Life Switch.spec) (G : Group) : h.now.later = 0 → h.gain G h.now.first ≤ 0 := by auto_hence
theorem second_ (h : Life Switch.spec) (G : Group) : h.gain G h.now.second ≤ 0 := by auto_hence
/-- Everybody can take the coins once. The token of this gain is another one after `take`. -/
theorem by_a_life (h : Three) (G : Group) : ∃ x : Life Money.spec, x = (if h.switch.now.later = 0 then h.one else h.two) ∧
    (h.switch.now.first = h.one.me → h.switch.now.second = h.two.me → h.switch.gain G x.me ≤ 0) := by
  refine ⟨_,rfl,fun a b => ?_⟩
  split
  · next e => rw [← a]; exact first_ h.switch G e
  · rw [← b]; exact second_ h.switch G
/-- The same with the token itself, which the check knows. -/
theorem by_a_token (h : Three) (G : Group) : ∃ t : Address, t = (if h.switch.now.later = 0 then h.one.me else h.two.me) ∧
    (h.switch.now.first = h.one.me → h.switch.now.second = h.two.me → h.switch.gain G t ≤ 0) := by
  refine ⟨_,rfl,fun a b => ?_⟩
  split
  · next e => rw [← a]; exact first_ h.switch G e
  · rw [← b]; exact second_ h.switch G
theorem fix_life (h : Three) (G : Group) : ∃ x : Life Money.spec, x = h.two ∧ (h.switch.now.second = h.two.me → h.switch.gain G x.me ≤ 0) :=
  ⟨_,rfl,fun b => b ▸ second_ h.switch G⟩
