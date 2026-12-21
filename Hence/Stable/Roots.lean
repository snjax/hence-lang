import Hence.Stable.Hint
import Hence.Stable.CompareY
import Hence.Stable.Scratch

namespace Hence.Stable.Roots
open DSL.Examples.StableMath EVM
variable {x y z d u v input output px py unitOut rate wl wh dl dh uz aux : Nat}

theorem reserve_word (h : x ≤ reserveMax) : x < modulus := Nat.lt_of_le_of_lt h (by decide)
theorem root_word (h : d ≤ dMax) : d < modulus := Nat.lt_of_le_of_lt h (by decide)

theorem dRoot (i : Input) (e : Storage.Env) (s : Storage.State)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (bx : x ≤ reserveMax) (by' : y ≤ reserveMax) (bz : z ≤ reserveMax)
    (solved : solveD x y z = some d) (low : wl < modulus) (high : wh < modulus)
    (product : wl+modulus*wh = weight x y z) (rateEq : rate = stableRate*(x+y+z)) :
    ArithmeticPath ⟨i,e,s,scratch [x,y,z,0,input,output,px,py,unitOut,0,u,0,wl,wh,rate]⟩
      795 [10,rate/stableRate,rate/stableHalfRate,0,2,1365,885] 885 [d] := by
  let c : ArithmeticContext :=
    ⟨i,e,s,scratch [x,y,z,0,input,output,px,py,unitOut,0,u,0,wl,wh,rate]⟩
  have sz : 480 ≤ c.m.length := by simp [c]
  have sum : read 32 (c.m.drop 448) = stableRate*(x+y+z) := by
    subst rate
    exact scratch_read rfl (by decide) (Predicate.sum_fits bx by' bz)
  have l : read 32 (c.m.drop 384) = wl := scratch_read rfl (by decide) low
  have h : read 32 (c.m.drop 416) = wh := scratch_read rfl (by decide) high
  have correct := Predicate.dCorrect hx hy hz bx by' bz solved sz sum
    (by rw [l,h,product])
  rw [show rate / stableHalfRate = 2*(x+y+z) by omega]
  exact Hint.solve (Hint.d sz) correct 10 _ (by decide) (by decide)

theorem yRoot (i : Input) (e : Storage.Env) (s : Storage.State)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hd : 0 < d)
    (by' : y ≤ reserveMax) (bz : z ≤ reserveMax) (bd : d ≤ dMax)
    (solved : solveY u z d = some v) (low : dl < modulus) (high : dh < modulus)
    (product : dl+modulus*dh = fourth d) (rateEq : uz = stableRate*(u+z))
    (limit : stableRate*(u+y+z) < modulus) (known : u < 2^121 → wl = 27*u*z) :
    ArithmeticPath ⟨i,e,s,scratch [x,y,z,dl,input,output,px,py,unitOut,d,u,uz,wl,wh,rate,dh,aux]⟩
      1002 [10,y,y,0,2,1433,1075] 1075 [min y v] := by
  let c : ArithmeticContext :=
    ⟨i,e,s,scratch [x,y,z,dl,input,output,px,py,unitOut,d,u,uz,wl,wh,rate,dh,aux]⟩
  have sz : 544 ≤ c.m.length := by simp [c]
  have l : read 32 (c.m.drop 96) = dl := scratch_read rfl (by decide) low
  have h : read 32 (c.m.drop 480) = dh := scratch_read rfl (by decide) high
  have bu : u < modulus := by omega
  have target : Predicate.Target c u d :=
    ⟨sz,by rw [l,h,product],scratch_read rfl (by decide) bu,⟨hu,bu⟩,⟨hd,bd⟩⟩
  have r : read 32 (c.m.drop 352) = uz := scratch_read rfl (by decide) (by omega)
  have w : u < 2^121 → read 32 (c.m.drop 384) = 27*u*z := by
    intro small
    have word : wl < modulus := by
      rw [known small]
      exact Nat.lt_of_le_of_lt
        (Nat.mul_le_mul (Nat.mul_le_mul_left 27 (Nat.le_of_lt small)) bz) (by decide)
    exact Eq.trans (scratch_read rfl (by decide) word) (known small)
  have correct := Predicate.yCorrect target hy hz by' bz solved
    (scratch_read rfl (by decide) (reserve_word bz))
    (scratch_read rfl (by decide) (root_word bd)) (r.trans rateEq) limit w
  exact Hint.solve (Hint.y sz) correct 10 _ (by decide) (by decide)

end Hence.Stable.Roots
