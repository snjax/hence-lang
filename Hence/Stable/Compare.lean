import Hence.EVM.WideScale
import Hence.Stable.PredicatePaths
import Hence.Stable.Arithmetic
import Hence.Stable.Loop

namespace Hence.Stable.Predicate
open DSL.Examples.StableMath EVM
variable {x y z d t u v : Nat} {c : ArithmeticContext}

theorem flag_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    flag P = flag Q := by
  by_cases yes : P
  · simp [flag,yes,h.mp yes]
  · simp [flag,yes,mt h.mpr yes]

private theorem take_one {P : Prop} [Decidable P] : ((if P then 1 else 0 : Nat) = 1) ↔ P := by
  by_cases h : P <;> simp [h]

theorem d_match (solved : solveD x y z = some d) :
    ((stableRate*(x+y+z)-stableSlope*t)*weight x y z ≤ fourth t) ↔ d ≤ t := by
  have crossing := solveD_iff.mp solved
  have good : upperD x y z t = some 1 ↔ d ≤ t :=
    ⟨crossing.le (d_mono _ _ _),fun h => d_mono x y z d t h crossing.1⟩
  rw [←good,Nat.sub_mul]
  simp only [upperD,Option.some.injEq,take_one]
  unfold lhs rhs
  omega

theorem y_match (hu : 0 < u) (hz : 0 < z) (hd : 0 < d)
    (solved : solveY u z d = some v) (small : t < y) :
    (fourth d ≤ (stableRate*(u+t+z)-stableSlope*d)*weight u t z) ↔ min y v ≤ t := by
  have crossing := (solveY_iff hu hz hd).mp solved
  have good : upperY u z d t = some 1 ↔ min y v ≤ t := by
    constructor
    · intro ok
      have := crossing.le (y_mono _ _ _) ok
      omega
    · intro h
      exact y_mono u z d v t (by omega) crossing.1
  have positive : 0 < fourth d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hd) hd) hd
  rw [←good,Nat.sub_mul]
  simp only [upperY,Option.some.injEq,take_one]
  unfold lhs rhs
  omega

theorem comparison (h l k n t hi lo tries test dest : Nat) (words : l < modulus) (word : n < modulus) :
    ArithmeticPath c 1591 [k,n,h,l,t,hi,lo,tries,test,dest] 1603
      [flag (n+modulus*k ≤ l+modulus*h),t,hi,lo,tries,test,dest] := by
  have p := compare c.i c.e c.s k n h l t hi lo tries test dest c.m
  rw [flag_iff (Wide.ge (h := h) (h' := k) words word)] at p
  exact ⟨_,p⟩

theorem fourth_square (t : Nat) : t*t*(t*t) = fourth t := by
  rw [fourth,Nat.mul_assoc (t*t) t t]

theorem square_fits (le : t ≤ dMax) : t*t < modulus :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul le le) (by decide)

theorem rate_fits (le : t ≤ dMax) : stableSlope*t < modulus :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (by decide)

theorem sum_fits (hx : x ≤ reserveMax) (hy : y ≤ reserveMax) (hz : z ≤ reserveMax) :
    stableRate*(x+y+z) < modulus :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hx hy) hz)) (by decide)

theorem weight_fits (hx : x ≤ reserveMax) (hy : y ≤ reserveMax) (hz : z ≤ reserveMax) :
    weight x y z * (stableRate*(x+y+z)-stableSlope*t) < modulus*modulus := by
  have w : weight x y z ≤ weight reserveMax reserveMax reserveMax :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 hx) hy) hz
  have r : stableRate*(x+y+z)-stableSlope*t ≤ stableRate*(reserveMax+reserveMax+reserveMax) :=
    Nat.le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hx hy) hz))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul w r) (by decide)

theorem dCorrect (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (bx : x ≤ reserveMax) (by' : y ≤ reserveMax) (bz : z ≤ reserveMax)
    (solved : solveD x y z = some d) (sz : 480 ≤ c.m.length)
    (sum : read 32 (c.m.drop 448) = stableRate*(x+y+z))
    (packed : read 32 (c.m.drop 384) + modulus*read 32 (c.m.drop 416) = weight x y z) :
    Loop.Correct c 1365 885 d (2*(x+y+z)) := by
  have bound : 2*(x+y+z) ≤ dMax := by
    simp only [reserveMax,dMax,Nat.reducePow] at *
    omega
  refine ⟨⟨d_pos hx hy hz solved,(solveD_iff.mp solved).le (d_mono _ _ _) (d_high ..)⟩,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 bound) (by decide),
    by rw [destinations]; decide,by rw [destinations]; decide,?_⟩
  intro t hi lo tries _ lt
  have le := Nat.le_trans (Nat.le_of_lt lt) bound
  have sq := square_fits le
  have p := dSquare c.i c.e c.s t hi lo tries 1365 885 c.m
  rw [Nat.mod_eq_of_lt sq] at p
  refine ArithmeticPath.via p ?_
  have q := dRate c.i c.e c.s (Wide.high (t*t) (t*t)) (t*t*(t*t)%modulus)
    t hi lo tries 1365 885 c.m sz
  rw [sum,Nat.mod_eq_of_lt (rate_fits le)] at q
  refine ArithmeticPath.via q ?_
  let r := stableRate*(x+y+z)-stableSlope*t
  have rr : r < modulus := Nat.lt_of_le_of_lt (Nat.sub_le ..) (sum_fits bx by' bz)
  let wl := read 32 (c.m.drop 384)
  let wh := read 32 (c.m.drop 416)
  have exactScale := Wide.scale_small rr (show wh < modulus from read_lt 32 _)
    (show wl < modulus from read_lt 32 _) (by
      change r*(read 32 (c.m.drop 384)+modulus*read 32 (c.m.drop 416)) < _
      rw [packed,Nat.mul_comm]
      exact weight_fits bx by' bz)
  have k := dScale c.i c.e c.s r (Wide.high (t*t) (t*t)) (t*t*(t*t)%modulus)
    t hi lo tries 1365 885 c.m (by omega)
  change wl+modulus*wh = weight x y z at packed
  rw [packed] at exactScale
  have conv := comparison (c := c) (Wide.high (t*t) (t*t)) (t*t*(t*t)%modulus)
    (Wide.mid r wh wl) (r*wl%modulus) t hi lo tries 1365 885
    (Wide.low_lt _) (Wide.low_lt _)
  rw [exactScale,Wide.product sq sq,fourth_square,flag_iff (d_match solved)] at conv
  rw [←fourth_square] at conv
  unfold Wide.mid at conv
  rw [Nat.add_comm (Wide.high r wl),Nat.mul_comm r wl,Nat.mul_comm r wh,
    show Wide.high r wl = Wide.high wl r from by simp [Wide.high,Nat.mul_comm]] at conv
  exact ArithmeticPath.via k conv

end Hence.Stable.Predicate
