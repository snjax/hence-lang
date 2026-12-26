import Hence.Theory

/-! A theorem about a pool with the curve of StableSwap, from its source: swaps give no coin away. The proof takes the facts of a
swap from `each_step`, and the theory of the level from Hence/Core/Theory/Level.lean. -/
open Hence.Core Hence.Core.Spec.Level
hence_import Pool from "../examples/core/ThreePool.hence"

theorem ge_more {x y z x' y' z' A D : Nat} (h : Pool.level.ge x y z A D) (pos : 0 < D) (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    Pool.level.ge x' y' z' A D := by
  have := Above.more (m := 4) (c := 3*A) (S := x+y+z) (Q := 27*(x*y*z)) (S' := x'+y'+z') (Q' := 27*(x'*y'*z')) pos h (by omega)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz))
  exact this

theorem level_pos {x y z A D : Nat} (h : Pool.level.le x y z A D) (hA : 0 < A) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < D := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  subst zero
  have q : 0 < x*y*z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have s : 0 < 3*A*(x+y+z) := Nat.mul_pos (Nat.mul_pos (by decide) hA) (by omega)
  have := Nat.mul_pos s (Nat.mul_pos (by decide : 0 < 27) q)
  simp only [Pool.level.le, Nat.zero_pow (by decide : 0 < 4), Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h; omega

/-- What leaves, in whole coins, is no more than the curve allows. -/
theorem paid {gross rate share u r y : Nat} (hs : share ≤ 10^10) (gy : gross = if y < r*u then r*u - y else 0)
    (c : gross*rate/10000000000 ≤ gross) :
    y ≤ (r - ((gross - gross*rate/10000000000)/u + gross*rate/10000000000*share/10000000000/u))*u ∨ r*u ≤ y := by
  by_cases h : y < r*u
  · left
    rw [ite_eq_left h] at gy
    generalize gross*rate/10000000000 = f at *
    have k : f*share/10000000000 ≤ f := Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000000000]; exact Nat.mul_le_mul_left _ hs)
    have k' := Nat.le_trans (Nat.div_mul_le_self (f*share/10000000000) u) k
    have o := Nat.div_mul_le_self (gross-f) u
    rw [Nat.sub_mul, Nat.add_mul]; omega
  · right; omega

abbrev x0 (a : Pool.State) := a.reserve 0
abbrev x1 (a : Pool.State) := a.reserve 1 * 1000000000000
abbrev x2 (a : Pool.State) := a.reserve 2 * 1000000000000

local macro "unit " k:term:max : term => `(if $k = 0 then 1 else 1000000000000)
/-- The numbers of a swap, without the contract. -/
theorem numbers {r r' : Nat → Nat} {i j dx D A y gross rate share : Nat} (pos : 0 < D) (hs : share ≤ 10^10) (hi : i < 3) (hj : j < 3) (ne : ¬ i = j)
    (high : Pool.level.ge
      (if 0 = j then y else if 0 = i then (if i = 0 then r 0 else if i = 1 then r 1 * 1000000000000 else r 2 * 1000000000000) + dx * unit i else r 0)
      (if 1 = j then y else if 1 = i then (if i = 0 then r 0 else if i = 1 then r 1 * 1000000000000 else r 2 * 1000000000000) + dx * unit i else r 1 * 1000000000000)
      (if 2 = j then y else if 2 = i then (if i = 0 then r 0 else if i = 1 then r 1 * 1000000000000 else r 2 * 1000000000000) + dx * unit i else r 2 * 1000000000000) A D)
    (hg : gross = if y < if j = 0 then r 0 else if j = 1 then r 1 * 1000000000000 else r 2 * 1000000000000 then
      (if j = 0 then r 0 else if j = 1 then r 1 * 1000000000000 else r 2 * 1000000000000) - y else 0)
    (hc : gross*rate/10000000000 ≤ gross)
    (new : ∀ k, r' k = (r k - if k = j then (gross - gross*rate/10000000000) / unit j + gross*rate/10000000000*share/10000000000 / unit j else 0) + if k = i then dx else 0) :
    (∀ k, r k ≤ r' k) ∨ Pool.level.ge (r' 0) (r' 1 * 1000000000000) (r' 2 * 1000000000000) A D := by
  by_cases zero : gross = 0
  · exact .inl fun k => by rw [new k]; simp [zero]
  right
  have p (u z : Nat) (e : gross = if y < z*u then z*u - y else 0) :
      y ≤ (z - ((gross - gross*rate/10000000000)/u + gross*rate/10000000000*share/10000000000/u))*u := by
    refine (paid (u := u) (r := z) hs e hc).resolve_right fun no => zero ?_
    rw [e, ite_eq_right (by omega)]
  have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have j3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rw [new 0, new 1, new 2]
  clear new
  rcases i3 with rfl | rfl | rfl <;> rcases j3 with rfl | rfl | rfl <;> first
    | (exfalso; omega)
    | (simp only [reduceIte, Nat.reduceEqDiff, Nat.sub_zero, Nat.add_zero, Nat.one_ne_zero, Nat.zero_ne_one, Nat.mul_one, Nat.add_mul] at high hg ⊢
       first
       | exact ge_more high pos (by omega) (by omega) (p _ _ hg)
       | exact ge_more high pos (by omega) (p _ _ hg) (by omega)
       | exact ge_more high pos (by simpa using p 1 _ (by simpa using hg)) (by omega) (by omega))

/-- A swap never lowers the level of the curve. -/
theorem swap_keeps {a b : Pool.State} {c xs} (steady : a.startA = a.endA) (hA : 0 < a.endA) (share : a.adminShare ≤ 10^10)
    (s : Pool.Step a c "exchange" xs b) :
    (∀ k, a.reserve k ≤ b.reserve k) ∨
    ∃ D, 0 < D ∧ Pool.level.le (x0 a) (x1 a) (x2 a) a.endA D ∧ Pool.level.ge (x0 b) (x1 b) (x2 b) a.endA D := by
  each_step s
  have eA : A = a.endA := by simp_all only [Nat.lt_irrefl, ite_false, Nat.sub_self, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, ite_self]
  have low := ‹Pool.level.le _ _ _ _ D›
  have high := ‹Pool.level.ge _ _ _ _ D›
  have new := ‹∀ k, b.reserve k = _›
  have hc := ‹charge ≤ gross›
  have pos := level_pos low (eA ▸ hA) ‹0 < «x[0]»› ‹0 < «x[1]»› ‹0 < «x[2]»›
  have e0 := ‹«x[0]» = _›; have e1 := ‹«x[1]» = _›; have e2 := ‹«x[2]» = _›; have ec := ‹charge = _›
  have hg := ‹gross = _›; have hi := ‹i < 3›; have hj := ‹j < 3›; have ne := ‹¬ i = j›
  subst eA; subst e0; subst e1; subst e2; subst ec
  exact (numbers pos share hi hj ne high hg hc new).imp id fun h => ⟨D,pos,low,h⟩
/-- The level of the reserves in the state `a`, against that in `b`. -/
def KeptLevel (a b : Pool.State) : Prop :=
  Kept 4 (3*a.endA) (x0 a + x1 a + x2 a) (27*(x0 a*x1 a*x2 a)) (x0 b + x1 b + x2 b) (27*(x0 b*x1 b*x2 b))

theorem swap_fixed {a b : Pool.State} {c xs} (s : Pool.Step a c "exchange" xs b) :
    b.startA = a.startA ∧ b.endA = a.endA := by
  each_step s
  exact ⟨‹_›,‹_›⟩

/-- Swaps by anybody, as many as they like, while the amplification rests: if no reserve has grown, all are as before.
So nobody gets a coin out of the pool by swaps without bringing another one. -/
theorem no_free_coins {a b : Pool.State} {ts : List Pool.model.Turn} (h : Pool.model.History a ts b) (only : ∀ t ∈ ts, t.method = "exchange")
    (steady : a.startA = a.endA) (less : ∀ k, b.reserve k ≤ a.reserve k) : ∀ k < 3, b.reserve k = a.reserve k := by
  let R (a b : Pool.State) := a.startA = a.endA → 0 < a.endA → b.startA = a.startA ∧ b.endA = a.endA ∧ KeptLevel a b
  have va : Pool.Valid a := h.first
  have l : R a b := by
    refine h.relates_only (R := R) (fun a _ _ _ => ⟨rfl,rfl,.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩) ?_ ?_ only
    · intro a b d x y s p
      have ⟨x1,x2,x⟩ := x s p
      have ⟨y1,y2,y⟩ := y (by omega) (by omega)
      refine ⟨by omega,by omega,?_⟩
      unfold KeptLevel at *
      rw [x2] at y
      exact x.trans (by decide) (by omega) y
    · intro a c m xs b va _ _ step kind s p
      cases kind
      have ⟨f1,f2⟩ := swap_fixed step
      have share : a.adminShare ≤ 10^10 := by simp only [Pool.Valid] at va; omega
      refine ⟨f1,f2,(swap_keeps s p share step).imp (fun g => ?_) id⟩
      have g0 := g 0; have g1 := Nat.mul_le_mul_right 1000000000000 (g 1); have g2 := Nat.mul_le_mul_right 1000000000000 (g 2)
      exact ⟨by simp only [x0,x1,x2]; omega,Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul g0 g1) g2)⟩
  have l0 := less 0; have l1 := Nat.mul_le_mul_right 1000000000000 (less 1); have l2 := Nat.mul_le_mul_right 1000000000000 (less 2)
  have p : 0 < a.endA := by simp only [Pool.Valid] at va; omega
  have e := (l steady p).2.2.no_free (by omega) (by simp only [x0,x1,x2]; omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul l0 l1) l2))
  simp only [x0,x1,x2] at e
  intro k lt
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> omega

open Lean in
#eval show CoreM Unit from do
  for t in [``swap_keeps,``no_free_coins] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"
