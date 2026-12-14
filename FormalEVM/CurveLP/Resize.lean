import FormalEVM.CurveLP.Layout

namespace FormalEVM.CurveLP
open EVM DSL.CurveLP
open LP (units limit)
set_option maxHeartbeats 450000

@[local simp] private theorem touched (t : Storage.State) (k : Nat) :
    (t.touch k).current = t.current := rfl
attribute [local simp] Storage.State.store_other

def increased (t : Storage.State) (e : Storage.Env) (a n : Nat) :=
  LP.credited (((t.touch 0).touch 1).store e 1 (t.current 1 + n)) e a n

def decreased (t : Storage.State) (e : Storage.Env) (a n : Nat) :=
  ((LP.debited (t.touch 0) e a n).touch 1).store e 1 (t.current 1 - n)

def reassigned (t : Storage.State) (e : Storage.Env) (a : Nat) := (t.touch 0).store e 0 a

variable {live : LP.Scope} {t : Storage.State} {s : DSL.State} {a : Nat}

theorem notSupply (a : Nat) : units a ≠ 1 := by unfold units; omega
theorem notOwner (a : Nat) : units a ≠ 0 := by unfold units; omega

theorem Represents.increase (h : Represents live t s) (e : Storage.Env)
    (ha : a < 2^160) (n : Nat) :
    Represents live (increased t e a n) (DSL.LP.mint s a n) := by
  refine ⟨⟨?_,?_,?_⟩,h.info.same ?_⟩
  · rw [increased,LP.credited,Storage.State.store_other _ _ (Ne.symm (notSupply a))]
    simp [h.ledger.total]
  · intro x hx
    rw [DSL.LP.balance_mint]
    by_cases same : a = x
    · subst x
      rw [increased,LP.credited,Storage.State.store_at,Storage.State.store_other _ _ (notSupply a)]
      simp [h.ledger.funds a ha,Nat.add_comm]
    · have diff : units x ≠ units a := by simpa [units] using Ne.symm same
      rw [increased,LP.credited,Storage.State.store_other _ _ diff,ite_eq_right same]
      simp [notSupply,h.ledger.funds x hx]
  · intro x y pair
    have diff : limit x y ≠ 1 := by have := LP.limit_ge x y; omega
    rw [increased,LP.credited,Storage.State.store_other _ _ (Ne.symm (LP.distinct ha x y))]
    simp [diff,h.ledger.limits x y pair]
  · intro k hk
    rw [increased,LP.credited,Storage.State.store_other _ _ (hk.units ha)]
    simp [hk.supply]

theorem Represents.decrease (h : Represents live t s) (e : Storage.Env)
    (ha : a < 2^160) (n : Nat) :
    Represents live (decreased t e a n) (DSL.LP.burn s a n) := by
  refine ⟨⟨?_,?_,?_⟩,h.info.same ?_⟩
  · simp [decreased,h.ledger.total]
  · intro x hx
    rw [DSL.LP.balance_burn,decreased,Storage.State.store_other _ _ (notSupply x)]
    by_cases same : a = x
    · subst x; simp [LP.debited,h.ledger.funds a ha]
    · have diff : units x ≠ units a := by simpa [units] using Ne.symm same
      simp [LP.debited,diff,same,h.ledger.funds x hx]
  · intro x y pair
    have diff : limit x y ≠ 1 := by have := LP.limit_ge x y; omega
    simp [decreased,LP.debited,diff,Ne.symm (LP.distinct ha x y),h.ledger.limits x y pair]
  · intro k hk
    simp [decreased,LP.debited,hk.supply,hk.units ha]

theorem Represents.appoint (h : Represents live t s) (e : Storage.Env) (a : Nat) :
    Represents live (reassigned t e a) (appoint s a) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩
  · simp [reassigned]; exact h.ledger.total
  · intro x hx; simp [reassigned,notOwner]; exact h.ledger.funds x hx
  · intro x y xy
    have diff : limit x y ≠ 0 := by have := LP.limit_ge x y; omega
    simp [reassigned,diff]; exact h.ledger.limits x y xy
  · rw [reassigned,Storage.State.store_at]; rfl
  · rw [reassigned,Storage.State.store_other _ _ (show metaKey ≠ 0 by decide)]
    exact h.info.header
  · rw [reassigned,Storage.State.store_other _ _ (show nameKey ≠ 0 by decide)]
    exact h.info.name
  · intro long
    rw [reassigned,Storage.State.store_other _ _ (show extraKey ≠ 0 by decide)]
    exact h.info.extra long
  · rw [reassigned,Storage.State.store_other _ _ (show symbolKey ≠ 0 by decide)]
    exact h.info.symbol

end FormalEVM.CurveLP
