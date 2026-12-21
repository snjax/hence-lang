import Hence.DSL.Examples.StableShape

namespace Hence.DSL.Examples.Stable
open StableMath

/-- Each choice in FullStable is optimal over the entire UInt domain.
    The debit bound models the definedness of the partial subtraction. -/
theorem Priced.extrema {p : Route} {s : State} {amount minimum d v : Nat}
    (q : Priced p s amount minimum d v) :
    let x := p.x s
    let y := p.y s
    let z := p.z s
    let u := p.u s amount
    let scale := unit p.output
    let dy := y - v
    (∀ k, d ≤ k ↔ lhs x y z ≤ rhs (weight x y z) k) ∧
    (∀ n, n ≤ dy ↔ n ≤ y ∧ Above u (y-n) z d) ∧
    (∀ f, f ≤ fee dy ↔ f * stableFeeDivisor ≤ dy) ∧
    (∀ a, a ≤ admin dy scale ↔ a * scale * stableAdminDivisor ≤ fee dy) ∧
    (∀ r, r ≤ payout dy scale ↔ r * scale + fee dy ≤ dy) := by
  have pos := unit_pos p.output
  refine ⟨fun k => ?_, fun n => ?_, fun f => Nat.le_div_iff_mul_le (by decide),
    fun a => ?_, fun r => ?_⟩
  · have below := q.cap.1
    simp [upperD] at below
    exact ⟨fun h => Nat.le_trans below (rhs_mono _ h),
      fun h => q.cap.le (d_mono _ _ _) (by simpa [upperD] using h)⟩
  · have above := q.priced.1
    simp [upperY] at above
    have gain := q.gain
    constructor
    · intro h
      exact ⟨by omega, Above.raiseY above (by omega)⟩
    · rintro ⟨h,ok⟩
      have := virtual_minimum q.priced ok
      omega
  · exact (Nat.le_div_iff_mul_le pos).trans (Nat.le_div_iff_mul_le (by decide))
  · rw [payout, Nat.le_div_iff_mul_le pos]
    have := fee_bound (p.y s - v)
    omega

end Hence.DSL.Examples.Stable
