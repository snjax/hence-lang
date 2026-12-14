import FormalEVM.Stable.History

namespace FormalEVM.Stable
open World World.Execution DSL.Examples.Stable DSL.Examples.StableMath
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

/-- Normalize only at the boundary where we compare native ERC-20 balances
    with reserves. Treasury fees are still held by the pool. -/
def surplus (z : System) (a : Nat) : Nat :=
  held (z.tokens a) * unit a - (z.pool (reserve a) + z.pool (treasury a) * unit a)

variable {k : Scopes} {j final : State} {z t last : System}
  {f : Frame} {out : Outcome} {calls : List Invocation} {receipts : List Outcome}
  {p q : Process} {u v w : DSL.State} {a : Nat}

private theorem seededMargin {s : DSL.State} {books : Books} {lp n : Nat}
    (init : s = DSL.empty)
    (ha : Vault.held 257 u = Vault.held 257 (books 30) + n * 10^12)
    (hb : Vault.held 257 v = Vault.held 257 (books 40) + n)
    (hc : Vault.held 257 w = Vault.held 257 (books 50) + n)
    (coin : listed a) :
    surplus ⟨seeded lp n,seededBooks books u v w⟩ a = surplus ⟨s,books⟩ a := by
  subst s
  rcases coin with rfl | rfl | rfl <;>
    simp [surplus,seededBooks,held,ha,hb,hc,seeded,reserve,treasury,unit,DSL.empty,Nat.add_mul] <;>
    omega

theorem Seed.Success.margin (pre : Custody z.pool z.tokens)
    (h : Seed.Success k z p q u v w out) (coin : listed a) :
    surplus (Seed.next z p u v w) a = surplus z a := by
  have admitted := (h.spec _ _).mpr ⟨rfl,rfl⟩
  have exec := admitted.2.2.2
  rw [seed_lookup] at exec
  obtain ⟨result,ran,ok,_⟩ := exec
  have returned : result.result = .success 0 := congrArg DSL.Outcome.result ok.symm
  obtain ⟨zero,other,_,fits,_⟩ := seed_required ran returned p.env.sender.isLt
  have init : z.pool = DSL.empty := pre.valid.2.resolve_right (by omega)
  have wire : Batch.n p * 10^12 < 2^256 := by
    change 3 * (10^12 * Batch.n p) < 2^256 at fits
    omega
  have sender := p.env.sender.isLt
  have ha := ((pre.covered 30 (.inl rfl)).asset.pull (by decide) (by decide) sender other wire h.children.1).2.1
  have hb := ((pre.covered 40 (.inr (.inl rfl))).asset.pull (by decide) (by decide) sender other
    (by omega : Batch.n p < 2^256) h.children.2.1).2.1
  have hc := ((pre.covered 50 (.inr (.inr rfl))).asset.pull (by decide) (by decide) sender other
    (by omega : Batch.n p < 2^256) h.children.2.2).2.1
  exact seededMargin init ha hb hc coin

private theorem paidMargin (fees cash y g scale : Nat) (le : debited g scale ≤ y) :
    cash * scale - (y - debited g scale + (fees + admin g scale)*scale) =
    (cash + payout g scale)*scale - (y + fees*scale) := by
  unfold debited at *
  simp only [Nat.add_mul] at *
  omega

private theorem swappedMargin {d : Route} {s : DSL.State} {books : Books} {n r : Nat}
    (ha : Vault.held 257 u = Vault.held 257 (books d.input) + n)
    (hb : Vault.held 257 w + payout (d.y s - r) (unit d.output) = Vault.held 257 (books d.output)) :
    surplus ⟨post d s n (d.y s-r),swapped books d u w⟩ a = surplus ⟨s,books⟩ a := by
  by_cases hi : a = d.input
  · subst a
    simp [surplus,swapped,held,post,reserve,treasury,Route.u,Route.x,d.separate.symm,ha,Nat.add_mul]
    omega
  by_cases ho : a = d.output
  · subst a
    simp only [surplus,swapped,ite_eq_right hi,held,←hb]
    have le := Nat.le_trans (debit_bound (d.y s-r) (unit d.output)) (Nat.sub_le _ _)
    simpa [post,reserve,treasury,d.separate,Route.y] using
      paidMargin (s (treasury d.output)) (Vault.held 257 w) _ _ _ le
  · simp [surplus,swapped,hi,ho,post,reserve,treasury,Ne.symm hi,Ne.symm ho]

theorem Trade.Success.margin {d : Route} {m : EVM.Bytes} {y : Nat}
    (pre : Custody z.pool z.tokens)
    (h : Trade.Success k z d p q y m u w out) :
    surplus (Trade.nextState z d (Trade.dx p.env) y u w) a = surplus z a := by
  have admitted := (h.spec _ _).mpr ⟨rfl,rfl⟩
  obtain ⟨_,_,other,_,_,_,_,price,paid,_⟩ := (swap_success_iff d).mp admitted
  have fit : Setup.output d z.pool y < 2^256 := Nat.lt_of_le_of_lt (Nat.le_of_eq paid) price.fit
  have ha := ((pre.covered d.input (inputListed d)).asset.pull (by decide) (by decide)
    p.env.sender.isLt other price.wire h.children.1).2.1
  have hb := ((pre.covered d.output (outputListed d)).asset.push (by decide) (by decide)
    p.env.sender.isLt other fit h.children.2).2
  exact swappedMargin ha hb

theorem Step.surplus_le (h : Linked k j z) (step : Step k j z f out t)
    (coin : listed a) : surplus z a ≤ surplus t a := by
  cases step with
  | rejected => exact Nat.le_refl _
  | @token b _ _ _ change =>
    by_cases same : a = b
    · subst b
      simp only [surplus,replaceToken,held]
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ change.covered) _
    · simp [surplus,replaceToken,same]
  | decoded _ _ _ _ change =>
    cases change with
    | unchanged => exact Nat.le_refl _
    | seed proof => exact Nat.le_of_eq (proof.margin h.valid coin).symm
    | trade _ proof => exact Nat.le_of_eq (proof.margin (a := a) h.valid).symm

/-- No call in the history consumes any part of the unaccounted balance. -/
theorem surplusHistory (trace : Explains (Linked k) (Step k) calls j z receipts final last)
    (coin : listed a) : surplus z a ≤ surplus last a := by
  induction trace with
  | nil => exact Nat.le_refl _
  | cons _ entry _ next _ ih => exact Nat.le_trans (next.surplus_le entry coin) ih

end FormalEVM.Stable
