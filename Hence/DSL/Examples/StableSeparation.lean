import Hence.DSL.Examples.StableLedger

namespace Hence.DSL.Examples.Stable
open StableMath

/- At each successful swap the exact invariant before and after the trade
   is separated by an integer d. There are two ways this inequality might
   be weak. The boundary can be exact and a tiny trade can have zero fees.
   This profile has only one asset with unit 1. A zero-fee trade can only
   pay that asset and must strictly increase the other two reserves in sum. -/

def Cap (s : State) (d : Nat) : Prop :=
  lhs (s (reserve 30)) (s (reserve 40)) (s (reserve 50)) ≤
    rhs (weight (s (reserve 30)) (s (reserve 40)) (s (reserve 50))) d

def coarse (s : State) : Nat := s (reserve 40) + s (reserve 50)

def Separated (s t : State) : Prop :=
  ∃ d, Cap s d ∧ Level t d ∧ (¬ Cap t d ∨ coarse s < coarse t)

variable {s t u : State} {d e x y z v scale g : Nat}

private theorem strict_rhs (w : Nat) (lt : d < e) : rhs w d < rhs w e := by
  apply Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right w (Nat.mul_le_mul_left stableSlope (Nat.le_of_lt lt)))
  have h := Nat.pow_lt_pow_left lt (show 4 ≠ 0 by decide)
  simpa [fourth,Nat.pow_succ] using h

theorem Cap.bound (lo : Level s d) (hi : Cap s e) : d ≤ e := by
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans lo hi) (strict_rhs _ lt)

theorem Separated.trans (before : Separated s t) (after : Separated t u) :
    Separated s u := by
  obtain ⟨d,start,middle,h⟩ := before
  obtain ⟨e,top,finish,k⟩ := after
  have le := top.bound middle
  refine ⟨d,start,Above.lower finish le,?_⟩
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact k.imp_right (Nat.lt_trans (h.resolve_left (fun no => no top)))
  · exact Or.inl fun cap => Nat.not_le_of_gt lt (cap.bound finish)

private theorem margin (x y z d : Nat) :
    rhs (weight x y z) d < lhs x y z ↔
    fourth d < (stableRate*(x+y+z) - stableSlope*d)*weight x y z := by
  rw [Nat.sub_mul]
  unfold rhs lhs
  omega

/-- Increasing any reserves preserves a strict polynomial inequality at fixed d.
    The cleared margin is a product of two nondecreasing natural numbers. -/
theorem Cap.lower (h : Cap s d)
    (a : t (reserve 30) ≤ s (reserve 30)) (b : t (reserve 40) ≤ s (reserve 40))
    (c : t (reserve 50) ≤ s (reserve 50)) : Cap t d := by
  apply Nat.le_of_not_gt
  intro lt
  apply Nat.not_lt_of_ge h
  simp only [GT.gt,margin] at lt ⊢
  exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul (by omega)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b) c))

theorem Separated.escape (trade : Separated s t) :
    s (reserve 30) < t (reserve 30) ∨ s (reserve 40) < t (reserve 40) ∨
    s (reserve 50) < t (reserve 50) := by
  obtain ⟨d,cap,_,strict⟩ := trade
  apply Decidable.byContradiction
  intro no
  simp only [not_or,Nat.not_lt] at no
  obtain ⟨a,b,c⟩ := no
  have rise := strict.resolve_left (fun no => no (cap.lower a b c))
  unfold coarse at rise
  omega

theorem Separated.irrefl (s : State) : ¬ Separated s s := by
  intro move
  have := move.escape
  omega

private theorem strict_raise (positive : 0 < weight x y z)
    (before : Above x y z d) (increase : y < v) :
    rhs (weight x v z) d < lhs x v z := by
  have rate : stableSlope*d ≤ stableRate*(x+y+z) :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right _ (fourth d)) before) positive
  have init : fourth d ≤ (stableRate*(x+y+z) - stableSlope*d)*weight x y z := by
    rw [Nat.sub_mul]
    unfold Above rhs lhs at before
    omega
  rw [margin]
  apply Nat.lt_of_le_of_lt init
  have more : stableRate*(x+y+z) - stableSlope*d < stableRate*(x+v+z) - stableSlope*d := by omega
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right more positive)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z (Nat.mul_le_mul_left _ (Nat.le_of_lt increase))))

private theorem strict_debit (large : stableFeeDivisor ≤ scale) (paid : 0 < payout g scale) :
    debited g scale < g := by
  have one := Nat.mul_le_mul_right scale (show 1 ≤ payout g scale from paid)
  rw [Nat.one_mul] at one
  have receipt : payout g scale * scale ≤ g - fee g := Nat.div_mul_le_self _ _
  have cut : admin g scale * scale ≤ fee g / stableAdminDivisor := Nat.div_mul_le_self _ _
  have f : 0 < fee g := by unfold fee; omega
  unfold debited
  rw [Nat.add_mul]
  omega

theorem cap_orient (p : Route) (s : State) (k : Nat) :
    Cap s k ↔ lhs (p.x s) (p.y s) (p.z s) ≤ rhs (weight (p.x s) (p.y s) (p.z s)) k := by
  cases p <;> simp [Cap,lhs,rhs,weight,Route.x,Route.y,Route.z,Route.input,Route.output,
    Route.third,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,Nat.mul_comm,Nat.mul_assoc,
    Nat.mul_left_comm]

variable {p : Route} {amount minimum : Nat}

theorem Priced.separated (q : Priced p s amount minimum d v) :
    Separated s (post p s amount (p.y s - v)) := by
  refine ⟨d,?_,?_,?_⟩
  · rw [cap_orient p]
    simpa [upperD] using q.cap.1
  · rw [orient p,x_post,y_post,z_post]
    exact retained q.priced (Nat.le_of_lt q.gain) _
  · by_cases fine : p.output = 30
    · right
      have pos := q.positive
      cases p <;>
        simp [coarse,post,Route.input,Route.output,Route.u,Route.x,reserve,treasury,unit] at fine ⊢ <;>
        omega
    · left
      rw [cap_orient p,x_post,y_post,z_post]
      have large : stableFeeDivisor ≤ unit p.output := by simp [unit,fine]
      have debit := strict_debit large (Nat.lt_of_lt_of_le q.limit q.enough)
      have initial : Above (p.u s amount) v (p.z s) d := by simpa [Above,upperY] using q.priced.1
      have positive := weight_pos (Nat.add_pos_left q.hx (amount * unit p.input))
        (y_pos (d_pos q.hx q.hy q.hz q.hd) q.priced) q.hz
      exact Nat.not_le_of_gt (strict_raise positive initial (by omega))

end Hence.DSL.Examples.Stable
