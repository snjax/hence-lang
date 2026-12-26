import Hence.Core.Theory.Level

/-!
The value of a share in a pool with a curve. The level of the balances is what
the pool is worth, and `level / supply` what a share is worth. No division is
needed: with the balances `x` and the supply `s` before, `y` and `t` after,
`Worth` says `level x / s ≤ level y / t`.
-/
namespace Hence.Core.Spec.Level

/-- What the curve has to do for that: its level grows with the balances, and in step with all of them. `le x D` and `ge x D` compare
the level of the balances `x` with `D`. -/
structure InStep {n : Nat} (le ge : (Fin n → Nat) → Nat → Prop) : Prop where
  more : ∀ {x y D}, (∀ i, x i ≤ y i) → 0 < D → ge x D → ge y D
  meet : ∀ {x D E}, le x D → ge x E → E ≤ D
  less : ∀ {x D E}, E ≤ D → ge x D → ge x E
  zero : ∀ x, ge x 0
  up : ∀ {x D k}, 0 < k → ge x D → ge (fun i => k * x i) (k * D)
  down : ∀ {x D k}, 0 < k → ge (fun i => k * x i) (k * D) → ge x D
  above : ∀ {x D k}, 0 < k → le x D → le (fun i => k * x i) (k * D)

variable {n : Nat} {le ge : (Fin n → Nat) → Nat → Prop} {x y z : Fin n → Nat} {s t u : Nat}

/-- A share is worth at least as much with the balances `y` and the supply `t` as with `x` and `s`. The factor `k` makes the
comparison as fine as one likes, since the curve knows whole numbers only. -/
def Worth (ge : (Fin n → Nat) → Nat → Prop) (x : Fin n → Nat) (s : Nat) (y : Fin n → Nat) (t : Nat) : Prop :=
  ∀ k, 0 < k → ∀ D, ge (fun i => k * (t * x i)) D → ge (fun i => k * (s * y i)) D

theorem Worth.refl : Worth ge x s x s := fun _ _ _ h => h

theorem Worth.trans (L : InStep le ge) (pos : 0 < t) (h : Worth ge x s y t) (g : Worth ge y t z u) (hs : 0 < s) (hu : 0 < u) : Worth ge x s z u := by
  intro k hk D a
  have a := L.up pos a
  have e₁ : (fun i => t * (k * (u * x i))) = fun i => (k*u) * (t * x i) := by funext i; ac_rfl
  have b := h (k*u) (Nat.mul_pos hk hu) _ (e₁ ▸ a)
  have e₂ : (fun i => (k*u) * (s * y i)) = fun i => (k*s) * (u * y i) := by funext i; ac_rfl
  have c := g (k*s) (Nat.mul_pos hk hs) _ (e₂ ▸ b)
  have e₃ : (fun i => (k*s) * (t * z i)) = fun i => t * (k * (s * z i)) := by funext i; ac_rfl
  exact L.down pos (e₃ ▸ c)

/-- The method has rounded the level before up to `B`, and the one after down to `F`, and has moved the supply no further than these allow. -/
theorem Worth.of_level (L : InStep le ge) (hs : 0 < s) (ht : 0 < t) {B F : Nat} (before : le x B) (after : ge y F) (h : t * B ≤ s * F) :
    Worth ge x s y t := by
  intro k hk D a
  have e₁ : (fun i => k * (t * x i)) = fun i => (k*t) * x i := by funext i; ac_rfl
  have e₂ : (fun i => (k*s) * y i) = fun i => k * (s * y i) := by funext i; ac_rfl
  have b := L.meet (L.above (Nat.mul_pos hk ht) before) (e₁ ▸ a)
  refine L.less (Nat.le_trans b ?_) (e₂ ▸ L.up (Nat.mul_pos hk hs) after)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left k h

/-- Each balance has kept its part for each share, as when somebody takes a part of all of them. -/
theorem Worth.of_parts (L : InStep le ge) (h : ∀ i, t * x i ≤ s * y i) : Worth ge x s y t := by
  intro k _ D a
  rcases Nat.eq_zero_or_pos D with rfl | pos
  · exact L.zero _
  · exact L.more (fun i => Nat.mul_le_mul_left k (h i)) pos a

/-- Shares minted for a deposit that lifts the level from `B` to `F`, rounded down. -/
theorem minted_fair {s B F : Nat} (_pos : 0 < B) (up : B ≤ F) : (s + s*(F-B)/B) * B ≤ s*F := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le up
  rw [Nat.add_sub_cancel_left,Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _

/-- Shares burned for a withdrawal that lowers the level from `B` to `F`, rounded up. -/
theorem burned_fair {s B F b : Nat} (down : F ≤ B) (enough : s*(B-F) ≤ b*B) : (s - b) * B ≤ s*F := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le down
  rw [Nat.add_sub_cancel_left] at enough
  rw [Nat.sub_mul]
  have := Nat.mul_add s F d
  omega

/-- What is left of `x` when `b` of `s` shares take their part of it, rounded down. -/
theorem part_left {x s b : Nat} (_le : b ≤ s) : (s - b) * x ≤ s * (x - x*b/s) := by
  rw [Nat.sub_mul,Nat.mul_sub]
  have := Nat.mul_div_le (x*b) s
  rw [Nat.mul_comm x b] at *
  omega

/-- Powers of a larger number run away. -/
theorem grows_past (n m : Nat) : ∀ j, n^j * (n + j*m) ≤ n * (n+m)^j
  | 0 => by simp
  | j+1 => by
    have h := Nat.mul_le_mul_right (n+m) (grows_past n m j)
    calc n^(j+1) * (n + (j+1)*m) ≤ n^j * (n + j*m) * (n+m) := by
          rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          have : n*(n + (j+1)*m) + j*m*m = (n + j*m)*(n+m) := by grind
          omega
      _ ≤ _ := h
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- More shares for the same balances are worth less each. This is what somebody sees who looks while a deposit runs: the new shares
exist and the balances are the old ones. -/
theorem Worth.not_diluted (L : InStep le ge) (hs : 0 < s) (more : s < t) {D B : Nat} (pos : 0 < D) (some : ge x D) (all : le x B) : ¬ Worth ge x s x t := by
  intro h
  have go : ∀ j, ge (fun i => s^j * x i) (t^j * D) := by
    intro j
    induction j with
    | zero => simpa using some
    | succ j ih =>
      have a := L.up (Nat.lt_trans hs more) ih
      have e₁ : (fun i => t * (s^j * x i)) = fun i => s^j * (t * x i) := by funext i; ac_rfl
      have b := h (s^j) (Nat.pow_pos hs) _ (e₁ ▸ a)
      have e₂ : (fun i => s^j * (s * x i)) = fun i => s^(j+1) * x i := by funext i; rw [Nat.pow_succ]; ac_rfl
      have e₃ : t * (t^j * D) = t^(j+1) * D := by rw [Nat.pow_succ]; ac_rfl
      exact e₃ ▸ e₂ ▸ b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt more
  have top := L.meet (L.above (Nat.pow_pos hs) all) (go (s*B))
  have low := grows_past s (m+1) (s*B)
  have : s * (s + m + 1)^(s*B) ≤ s * (s^(s*B) * B) := Nat.mul_le_mul_left s (Nat.le_trans (Nat.le_mul_of_pos_right _ pos) top)
  have : s^(s*B) * (s + s*B*(m+1)) ≤ s^(s*B) * (s*B) := by
    calc _ ≤ _ := low
      _ ≤ _ := this
      _ = _ := by ac_rfl
  have := Nat.le_of_mul_le_mul_left this (Nat.pow_pos hs)
  have : s*B ≤ s*B*(m+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  omega

/-- In whole numbers, as a user states it. -/
theorem Worth.read (h : Worth ge x s y t) {D : Nat} (a : ge (fun i => t * x i) D) : ge (fun i => s * y i) D := by
  have := h 1 Nat.one_pos D
  simp only [Nat.one_mul] at this
  exact this a

/-- The curve of StableSwap for `n` coins, with the sum `S` and the product `P` of the balances. -/
theorem InStep.stable {c d : Nat} {S P : (Fin n → Nat) → Nat} (hc : 0 < c)
    (mono : ∀ {x y}, (∀ i, x i ≤ y i) → S x ≤ S y ∧ P x ≤ P y) (sum : ∀ x k, S (fun i => k * x i) = k * S x)
    (product : ∀ x k, P (fun i => k * x i) = k^n * P x) :
    InStep (fun x D => Below (n+1) c (S x) (d * P x) D) (fun x D => Above (n+1) c (S x) (d * P x) D) where
  more h pos a := a.more pos (mono h).1 (Nat.mul_le_mul_left _ (mono h).2)
  meet b a := b.above_le (Nat.succ_ne_zero _) hc a
  less h a := a.less hc h
  zero x := by simp [Above]
  up {x D k} _ a := by
    unfold Above at *
    rw [sum,product]
    have := Nat.mul_le_mul_left (k^(n+1)) a
    calc _ = k^(n+1) * (D^(n+1) + c*D*(d*P x)) := by rw [Nat.mul_pow]; grind
      _ ≤ _ := this
      _ = _ := by grind
  down {x D k} hk a := by
    unfold Above at *
    rw [sum,product] at a
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos hk : 0 < k^(n+1))
    calc k^(n+1) * (D^(n+1) + c*D*(d*P x)) = _ := by rw [Nat.mul_add,← Nat.mul_pow]; grind
      _ ≤ _ := a
      _ = _ := by grind
  above {x D k} _ b := by
    unfold Below at *
    rw [sum,product]
    have := Nat.mul_le_mul_left (k^(n+1)) b
    calc _ = k^(n+1) * ((c*S x + D) * (d*P x)) := by grind
      _ ≤ _ := this
      _ = _ := by rw [Nat.mul_add,← Nat.mul_pow]; grind

end Hence.Core.Spec.Level
