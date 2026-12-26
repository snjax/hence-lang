import Hence.Theory
open Hence.Core Spec Theory
hence_import Payer from "../Payer.hence"
hence_import Money from "../Money.hence"
hence_together Both with payer : Payer, coin : Money

/-- Everybody can call `pay`, so this is false. -/
theorem never_pays (h : Both) (own : h.payer.start.coin = h.coin.me) : h.payer.now.given = h.payer.start.given := by
  have := h.turns.coupled (M := fun i => inferInstance) (i := .payer) (j := .coin) (by decide) (fun _ _ => h.me_inj) h.mem_family
    (α := Unit) (I := fun _ => True) (N := fun _ => ()) (Moves := fun _ _ vs _ _ => vs = [1]) (G := fun _ => True)
    (Q := fun q => q.method = "transfer") (W := fun _ _ => True) (J := fun (a : Payer.State) => a.coin = h.coin.me)
    (R := fun (a : Payer.State) _ (b : Payer.State) _ => b.given = a.given)
    (by intros; exact ⟨trivial,rfl⟩)
    (by
      intro a c q xs b vs _ _ s _ is _
      rw [is] at s
      generalize q.args = args at s
      each_step s
      all_goals simp_all)
    (by
      intro a c m xs b _ _ s _ own x mem
      each_step s
      all_goals simp_all [Request.method,plain_name])
    (by
      intro a c m xs b n n' _ _ _ s _ own _ _ moved
      each_step s
      all_goals simp_all [Moved,Request.to]
      exact (moved rfl).elim)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ p q => q.trans p) nofun ((h.life .payer).birth (M := inferInstance)).1 ((h.life .coin).birth (M := inferInstance)).1
    (fun _ _ => trivial) (fun _ _ => trivial) trivial own trivial
  exact this.2.2
