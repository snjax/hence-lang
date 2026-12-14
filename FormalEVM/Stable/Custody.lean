import FormalEVM.Stable.Child
import FormalEVM.Stable.Arithmetic
import FormalEVM.Token.Vault
import FormalEVM.DSL.Examples.StableTotal

namespace FormalEVM.Stable
open DSL DSL.Examples.Stable DSL.Examples.StableMath

abbrev Books := Nat → State

def listed (a : Nat) : Prop := a = 30 ∨ a = 40 ∨ a = 50
theorem inputListed (p : Route) : listed p.input := by cases p <;> simp [listed,Route.input]
theorem outputListed (p : Route) : listed p.output := by cases p <;> simp [listed,Route.output]
theorem thirdListed (p : Route) : listed p.third := by cases p <;> simp [listed,Route.third]

def held := Vault.held 257

structure Covered (s : State) (a : Nat) (token : State) : Prop where
  asset : Vault.Asset 257 token
  cash : s (reserve a) + s (treasury a) * unit a ≤ held token * unit a

/-- The reserves plus accrued fees are covered by actual ERC-20 balances.
    Direct transfers into the pool can increase the surplus. -/
structure Custody (s : State) (t : Books) : Prop where
  valid : Valid s
  covered : ∀ a, listed a → Covered s a (t a)
  supply : s (.scalar "shares") < 2^96

variable {s : State} {t : Books} {a n lp : Nat} {u v w : State}
  {p : Route} {minimum d y : Nat}

theorem Covered.limits (h : Covered s a u) :
    s (reserve a) ≤ reserveMax ∧ s (treasury a) ≤ reserveMax := by
  have c := h.cash
  have l : held u ≤ 10^24 := h.asset.bound
  unfold unit reserveMax at *
  split at c <;> omega

theorem Custody.bounds (h : Custody s t) (a : Nat) (coin : listed a) :
    s (reserve a) ≤ reserveMax := (h.covered a coin).limits.1

theorem Custody.initial (assets : ∀ a, listed a → Vault.Asset 257 (t a)) :
    Custody empty t := by
  refine ⟨Valid.initial,fun a ha => ⟨assets a ha,?_⟩,by decide⟩
  simp [empty]

def seededBooks (t : Books) (u v w : State) : Books := fun a =>
  if a = 30 then u else if a = 40 then v else if a = 50 then w else t a

theorem Custody.seed (h : Custody empty t) (sender : lp < 2^160) (other : lp ≠ 257)
    (positive : 0 < n) (wire : n * 10^12 < 2^256)
    (ca : Child (t 30) "transferFrom" [lp,257,n*10^12] u)
    (cb : Child (t 40) "transferFrom" [lp,257,n] v)
    (cc : Child (t 50) "transferFrom" [lp,257,n] w) :
    Custody (seeded lp n) (seededBooks t u v w) ∧ n * 10^12 ≤ 10^24 := by
  obtain ⟨aa,ha,_⟩ := (h.covered 30 (.inl rfl)).asset.pull (by decide) (by decide)
    sender other wire ca
  obtain ⟨ab,hb,_⟩ := (h.covered 40 (.inr (.inl rfl))).asset.pull (by decide) (by decide)
    sender other (by omega : n < 2^256) cb
  obtain ⟨ac,hc,_⟩ := (h.covered 50 (.inr (.inr rfl))).asset.pull (by decide) (by decide)
    sender other (by omega : n < 2^256) cc
  have lim : Vault.held 257 u ≤ 10^24 := aa.bound
  refine ⟨⟨⟨seeded_valid sender n,.inr ?_⟩,?_,?_⟩,by omega⟩
  · simp [seeded,reserve,positive]
  · intro a ha'
    rcases ha' with rfl|rfl|rfl
    · refine ⟨aa,?_⟩
      simp [seeded,seededBooks,reserve,treasury,held,unit]; omega
    · refine ⟨ab,?_⟩
      simp [seeded,seededBooks,reserve,treasury,held,unit]; omega
    · refine ⟨ac,?_⟩
      simp [seeded,seededBooks,reserve,treasury,held,unit]; omega
  · simp [seeded,reserve]; omega

def swapped (t : Books) (p : Route) (u v : State) : Books := fun a =>
  if a = p.input then u else if a = p.output then v else t a

theorem Custody.exchange (h : Custody s t) (sender : lp < 2^160) (other : lp ≠ 257)
    (q : Priced p s n minimum d y)
    (ca : Child (t p.input) "transferFrom" [lp,257,n] u)
    (cb : Child (t p.output) "transfer" [lp,payout (p.y s-y) (unit p.output)] v) :
    Custody (post p s n (p.y s-y)) (swapped t p u v) := by
  have x := h.covered p.input (inputListed p)
  have z := h.covered p.output (outputListed p)
  obtain ⟨aa,ha,_⟩ := x.asset.pull (by decide) (by decide) sender other q.wire ca
  obtain ⟨ab,hb⟩ := z.asset.push (by decide) (by decide) sender other q.fit cb
  have nonempty : s ≠ empty := by
    rintro rfl
    exact (Nat.lt_irrefl _) q.hx
  refine ⟨⟨q.preserves h.valid.1,.inr ?_⟩,?_,?_⟩
  · rw [scalar_post]; exact h.valid.2.resolve_left nonempty
  · intro a old
    by_cases hi : a = p.input
    · subst a
      rw [swapped,ite_eq_left rfl]
      refine ⟨aa,?_⟩
      simp [post,reserve,treasury,p.separate.symm, Route.u, Route.x, held, ha, Nat.add_mul]
      have := x.cash
      unfold held reserve treasury at this
      omega
    by_cases ho : a = p.output
    · subst a
      rw [swapped,ite_eq_right hi,ite_eq_left rfl]
      refine ⟨ab,?_⟩
      have le := Nat.le_trans (debit_bound (p.y s - y) (unit p.output)) (Nat.sub_le _ _)
      have cover := normalized_coverage z.cash le
      rw [show held (t p.output) = held v + payout (p.y s-y) (unit p.output) from hb.symm,
        Nat.add_sub_cancel] at cover
      simpa [post,reserve,treasury,p.separate,Route.y] using cover
    · rw [swapped,ite_eq_right hi,ite_eq_right ho]
      exact ⟨(h.covered a old).asset,by simpa [post,reserve,treasury,Ne.symm hi,Ne.symm ho]
        using (h.covered a old).cash⟩
  · rw [scalar_post]; exact h.supply

end FormalEVM.Stable
