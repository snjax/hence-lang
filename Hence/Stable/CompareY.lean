import Hence.Stable.Compare

namespace Hence.Stable.Predicate
open DSL.Examples.StableMath EVM
variable {c : ArithmeticContext} {d u v z y : Nat}

structure Target (c : ArithmeticContext) (u d : Nat) : Prop where
  allocated : 544 ≤ c.m.length
  target : read 32 (c.m.drop 96) + modulus * read 32 (c.m.drop 480) = fourth d
  loaded : read 32 (c.m.drop 320) = u
  value : 0 < u ∧ u < modulus
  root : 0 < d ∧ d ≤ dMax

private theorem target (ok : Target c u d) (h l t hi lo tries : Nat) (word : l < modulus) :
    ArithmeticPath c 1583 [h,l,t,hi,lo,tries,1433,1075] 1603
      [flag (fourth d ≤ l+modulus*h),t,hi,lo,tries,1433,1075] := by
  have endPath := comparison (c := c) h l (read 32 (c.m.drop 480)) (read 32 (c.m.drop 96))
    t hi lo tries 1433 1075 word (read_lt 32 _)
  rw [ok.target] at endPath
  exact ArithmeticPath.via (dTarget c.i c.e c.s _ _ _ _ _ _ _ _ c.m
    (Nat.le_trans (by decide) ok.allocated)) endPath

private theorem overflowPath (ok : Target c u d) (h l t hi lo tries n : Nat)
    (large : modulus*modulus ≤ n) :
    ArithmeticPath c 1574 [h,l,t,hi,lo,tries,1433,1075] 1603
      [flag (fourth d ≤ n),t,hi,lo,tries,1433,1075] := by
  have yes : fourth d ≤ n := Nat.le_trans (Nat.le_of_lt (fits ok.root.2)) large
  rw [show flag (fourth d ≤ n) = 1 by simp [flag,yes]]
  exact ⟨_,overflow ..⟩

private theorem multiply (ok : Target c u d) (h l t hi lo tries : Nat)
    (high : h < modulus) (low : l < modulus) :
    ArithmeticPath c 1519 [h,l,t,hi,lo,tries,1433,1075] 1603
      [flag (fourth d ≤ u*(l+modulus*h)),t,hi,lo,tries,1433,1075] := by
  have size : 352 ≤ c.m.length := Nat.le_trans (by decide) ok.allocated
  have p := yThird c.i c.e c.s h l t hi lo tries 1433 1075 c.m size
  have q := yCarry c.i c.e c.s (u*h%modulus) l t hi lo tries 1433 1075 c.m size
  rw [ok.loaded] at p q
  change Storage.Plain _ _ _
    ⟨1542,_,_⟩ _ _ ⟨if flag (Wide.high u l > Wide.mid u h l) = 0 then 1583 else 1574,_,_⟩ _ at q
  rcases Wide.scale ok.value.2 high low with ⟨top,noCarry,eq⟩|⟨big,large⟩
  · rw [ite_eq_left top] at p
    rw [ite_eq_left (show flag (Wide.high u l > Wide.mid u h l) = 0 by
      simp [flag,Nat.not_lt_of_ge noCarry])] at q
    rw [←eq]
    exact ArithmeticPath.via p (ArithmeticPath.via q (target ok _ _ _ _ _ _ (Wide.low_lt _)))
  · by_cases top : Wide.high u h = 0
    · rw [ite_eq_left top] at p
      have carry : Wide.mid u h l < Wide.high u l := big.resolve_left (by exact fun hn => hn top)
      rw [ite_eq_right (show ¬flag (Wide.high u l > Wide.mid u h l) = 0 by simp [flag,carry])] at q
      exact ArithmeticPath.via p (ArithmeticPath.via q (overflowPath ok _ _ _ _ _ _ _ large))
    · rw [ite_eq_right top] at p
      exact ArithmeticPath.via p (overflowPath ok _ _ _ _ _ _ _ large)

private theorem wideY (ok : Target c u d) (r t hi lo tries : Nat) (rate : r < modulus)
    (small : t ≤ reserveMax) (bz : z ≤ reserveMax)
    (third : read 32 (c.m.drop 64) = z) :
    ArithmeticPath c 1495 [r,t,hi,lo,tries,1433,1075] 1603
      [flag (fourth d ≤ r*weight u t z),t,hi,lo,tries,1433,1075] := by
  have prod := Nat.mul_le_mul bz small
  have two : z*t < modulus := Nat.lt_of_le_of_lt prod (by decide)
  have three : 27*(z*t) < modulus :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ prod) (by decide)
  have p := yLarge c.i c.e c.s r t hi lo tries 1433 1075 c.m
    (Nat.le_trans (by decide) ok.allocated)
  rw [third,Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt three] at p
  have q := multiply ok _ _ t hi lo tries (Wide.high_lt three rate)
    (Wide.low_lt (27*(z*t)*r))
  have eq : u*(27*(z*t)*r) = r*weight u t z := by
    unfold weight
    rw [Nat.mul_comm r,Nat.mul_comm z t,Nat.mul_left_comm u,Nat.mul_assoc]
    ac_rfl
  rw [Wide.product three rate,eq] at q
  exact ArithmeticPath.via p q

private theorem narrowY (ok : Target c u d) (r t hi lo tries : Nat)
    (small : t ≤ reserveMax) (bz : z ≤ reserveMax) (early : u < 2^121)
    (le : r ≤ stableRate*(u+t+z)) (known : u < 2^121 → read 32 (c.m.drop 384) = 27*u*z) :
    ArithmeticPath c 1470 [r,t,hi,lo,tries,1433,1075] 1603
      [flag (fourth d ≤ r*weight u t z),t,hi,lo,tries,1433,1075] := by
  have maximum : r ≤ stableRate*(2^121+reserveMax+reserveMax) := Nat.le_trans le
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt early) small) bz))
  have tr : t*r < modulus := Nat.lt_of_le_of_lt (Nat.mul_le_mul small maximum) (by decide)
  have w : 27*u*z < modulus :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt early)) bz) (by decide)
  have p := yEarly c.i c.e c.s r t hi lo tries 1433 1075 c.m
    (Nat.le_trans (by decide) ok.allocated)
  rw [known early,Nat.mod_eq_of_lt tr] at p
  have q := target ok (Wide.high (27*u*z) (t*r)) _ t hi lo tries (Wide.low_lt (27*u*z*(t*r)))
  have eq : 27*u*z*(t*r) = r*weight u t z := by unfold weight; ac_rfl
  rw [Wide.product w tr,eq] at q
  rw [eq] at p
  exact ArithmeticPath.via p q

theorem yCorrect (ok : Target c u d) (hy : 0 < y) (hz : 0 < z)
    (by' : y ≤ reserveMax) (bz : z ≤ reserveMax) (solved : solveY u z d = some v)
    (third : read 32 (c.m.drop 64) = z) (root : read 32 (c.m.drop 288) = d)
    (rate : read 32 (c.m.drop 352) = stableRate*(u+z)) (limit : stableRate*(u+y+z) < modulus)
    (known : u < 2^121 → read 32 (c.m.drop 384) = 27*u*z) :
    Loop.Correct c 1433 1075 (min y v) y := by
  have crossing := (solveY_iff ok.value.1 hz ok.root.1).mp solved
  have pos := y_pos ok.root.1 crossing
  refine ⟨⟨by omega,by omega⟩,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ by') (by decide),
    by rw [destinations]; decide,by rw [destinations]; decide,?_⟩
  intro t hi lo tries _ lt
  have small : t ≤ reserveMax := Nat.le_trans (Nat.le_of_lt lt) by'
  have fit : stableRate*t < modulus := by omega
  have bound : stableRate*(u+t+z) < modulus := by omega
  have p := yRate c.i c.e c.s t hi lo tries 1433 1075 c.m
    (Nat.le_trans (by decide) ok.allocated)
  rw [ok.loaded,root,rate,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt (rate_fits ok.root.2),
    show stableRate*(u+z)+stableRate*t = stableRate*(u+t+z) by omega,Nat.mod_eq_of_lt bound,
    Nat.shiftRight_eq_div_pow] at p
  rw [←flag_iff (y_match ok.value.1 hz ok.root.1 solved lt)]
  by_cases early : u < 2^121
  · rw [ite_eq_left (Nat.div_eq_of_lt early)] at p
    exact ArithmeticPath.via p (narrowY ok _ _ _ _ _ small bz early (Nat.sub_le ..) known)
  · rw [ite_eq_right (mt (Nat.div_eq_zero_iff_lt (by decide : 0 < 2^121)).mp early)] at p
    exact ArithmeticPath.via p (wideY ok _ _ _ _ _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) bound)
      small bz third)

end Hence.Stable.Predicate
