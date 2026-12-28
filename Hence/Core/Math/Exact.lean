import Hence.EVM.Wide

/-!
Division of a double word by a word, as straight code computes it.

Each theorem lists the operations of the code as equations, one per operation and in the order of
evaluation. An equation has its variable on the left. The other premises are conditions on the
inputs. `Tactic/Machine.lean` finds the operations in a goal by these statements alone.
-/
namespace Hence.Core.Math.Exact
open EVM

/-- The lowest set bit and the odd part. -/
theorem low_bit {d n : Nat} (pos : 0 < d) (lt : d < 2^n) :
    ∃ k v, d &&& (2^n-d) = 2^k ∧ k < n ∧ d = 2^k*v ∧ v%2 = 1 := by
  induction n generalizing d with
  | zero => simp at lt; omega
  | succ n ih =>
    rw [Nat.pow_succ] at lt ⊢
    have part := Nat.and_div_two (a := d) (b := 2^n*2-d)
    by_cases odd : d%2 = 1
    · refine ⟨0,d,?_,by omega,by simp,odd⟩
      have eq : (2^n*2-d)/2 = 2^n - (d/2 + 1) := by omega
      rw [eq] at part
      have zero : d/2 &&& (2^n-(d/2+1)) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and,Nat.testBit_two_pow_sub_succ (by omega : d/2 < 2^n)]
        cases (d/2).testBit i <;> simp
      have := Nat.and_mod_two_eq_one.mpr ⟨odd,show (2^n*2-d)%2 = 1 by omega⟩
      rw [Nat.pow_zero]
      omega
    · obtain ⟨k,v,eq,hk,split,hv⟩ := ih (d := d/2) (by omega) (by omega)
      refine ⟨k+1,v,?_,by omega,?_,hv⟩
      · rw [show (2^n*2-d)/2 = 2^n-d/2 by omega,eq] at part
        have := mt (Nat.and_mod_two_eq_one (a := d) (b := 2^n*2-d)).mp (fun h => odd h.1)
        rw [Nat.pow_succ]
        omega
      · rw [Nat.pow_succ,Nat.mul_right_comm,← split]
        omega

/-- One step for the inverse of an odd number: the number of correct bits doubles. -/
theorem lift {v a k s u i : Nat} (bound : k+k ≤ 256) (prev : v*a % 2^k = 1)
    (hs : s = v*a%modulus) (hu : u = (2+modulus-s)%modulus) (hi : i = a*u%modulus) :
    v*i % 2^(k+k) = 1 := by
  subst hu hi
  have small : s < modulus := hs ▸ Nat.mod_lt _ (by decide)
  have sub {j : Nat} (h : j ≤ 256) : 2^j ∣ modulus := Nat.pow_dvd_pow 2 h
  have reduced : s % 2^k = 1 := by
    rw [hs,Nat.mod_mod_of_dvd _ (sub (by omega))]; exact prev
  have one : 1 < 2^k := reduced ▸ Nat.mod_lt s (Nat.two_pow_pos k)
  have step : v * (a * ((2+modulus-s)%modulus) % modulus) % modulus = s*(2+modulus-s) % modulus := by
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_mod_mod,hs]
    exact (Nat.mod_mul_mod _ _ _).symm
  rw [← Nat.mod_mod_of_dvd _ (sub bound),step,Nat.mod_mod_of_dvd _ (sub bound)]
  have rep := Nat.mod_add_div s (2^k)
  rw [reduced] at rep
  have ident : s*(2+modulus-s) + 2^(k+k)*((s/2^k)*(s/2^k)) = 1 + modulus*s := by
    have h : (2+modulus-s) + s = 2+modulus := by omega
    rw [Nat.pow_add]
    generalize 2^k = b at *
    generalize 2+modulus-s = t at *
    grind
  obtain ⟨c,hc⟩ := sub bound
  have big : 1 < 2^(k+k) := by rw [Nat.pow_add]; exact Nat.lt_of_lt_of_le one (Nat.le_mul_of_pos_right _ (by omega))
  have r : (1+modulus*s) % 2^(k+k) = 1 := by
    rw [hc,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt big]
  rw [← ident,Nat.add_mul_mod_self_left] at r
  exact r

/-- The usual first approximation has four correct bits. -/
theorem first {v m i : Nat} (odd : v%2 = 1) (hm : m = v*3%modulus) (hi : i = m ^^^ 2) :
    v*i % 2^4 = 1 := by
  have low : i % 16 = (v%16*3%16) ^^^ 2 := by
    subst hi hm
    rw [show (16:Nat) = 2^4 from rfl,Nat.xor_mod_two_pow,
      Nat.mod_mod_of_dvd _ (show 2^4 ∣ modulus from Nat.pow_dvd_pow 2 (by decide)),← Nat.mod_mul_mod]
  have small : v%16 < 16 := Nat.mod_lt _ (by decide)
  have par : v%16%2 = 1 := by omega
  rw [show (2:Nat)^4 = 16 from rfl,Nat.mul_mod,low]
  revert small par
  generalize v%16 = w
  revert w
  decide

/-- The high word of a product from its remainders by `2^256` and `2^256-1`. -/
theorem high {a b l m t f h : Nat} (hl : l = a*b%modulus)
    (hm : m = if modulus-1 = 0 then 0 else a*b%(modulus-1)) (ht : t = (m+modulus-l)%modulus)
    (hf : f = flag (m < l)) (hh : h = (t+modulus-f)%modulus) (ha : a < modulus) (hb : b < modulus) :
    h = a*b/modulus := by
  rw [ite_eq_right (by decide)] at hm
  subst hl hm ht hf hh
  exact Wide.high_eq ha hb

/-- The same where the zero case of the second remainder is already decided. -/
theorem high' {a b l m t f h : Nat} (hl : l = a*b%modulus)
    (hm : m = a*b%(modulus-1)) (ht : t = (m+modulus-l)%modulus)
    (hf : f = flag (m < l)) (hh : h = (t+modulus-f)%modulus) (ha : a < modulus) (hb : b < modulus) :
    h = a*b/modulus := high hl (hm.trans (ite_eq_right (by decide)).symm) ht hf hh ha hb

section
variable {h l r d q : Nat}

/-- The quotient from the remainder `r`, by the inverse of the odd part of `d`. -/
theorem quotient {b a c n t o c' n' p g w y m i0 s1 u1 i1 s2 u2 i2 s3 u3 i3 s4 u4 i4 s5 u5 i5 s6 u6 i6 : Nat}
    (hb : b = flag (l < r)) (ha : a = (h+modulus-b)%modulus) (hc : c = (l+modulus-r)%modulus)
    (hn : n = (0+modulus-d)%modulus) (ht : t = d &&& n) (ho : o = d/t) (hc' : c' = c/t)
    (hn' : n' = (0+modulus-t)%modulus) (hp : p = n'/t) (hg : g = (p+1)%modulus)
    (hw : w = a*g%modulus) (hy : y = c' ||| w)
    (hm : m = o*3%modulus) (h0 : i0 = m ^^^ 2)
    (hs1 : s1 = o*i0%modulus) (hu1 : u1 = (2+modulus-s1)%modulus) (h1 : i1 = i0*u1%modulus)
    (hs2 : s2 = o*i1%modulus) (hu2 : u2 = (2+modulus-s2)%modulus) (h2 : i2 = i1*u2%modulus)
    (hs3 : s3 = o*i2%modulus) (hu3 : u3 = (2+modulus-s3)%modulus) (h3 : i3 = i2*u3%modulus)
    (hs4 : s4 = o*i3%modulus) (hu4 : u4 = (2+modulus-s4)%modulus) (h4 : i4 = i3*u4%modulus)
    (hs5 : s5 = o*i4%modulus) (hu5 : u5 = (2+modulus-s5)%modulus) (h5 : i5 = i4*u5%modulus)
    (hs6 : s6 = o*i5%modulus) (hu6 : u6 = (2+modulus-s6)%modulus) (h6 : i6 = i5*u6%modulus)
    (hq : q = y*i6%modulus)
    (pos : 0 < d) (hd : d < modulus) (hl : l < modulus) (fits : h < d)
    (rem : (modulus*h+l)%d = r) : q = (modulus*h+l)/d := by
  obtain ⟨k,v,bit,hk,split,odd⟩ := low_bit pos hd
  have hn : n = modulus-d := by rw [hn,Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) pos)
  rw [hn,bit] at ht
  have two := Nat.two_pow_pos k
  have cut : modulus = 2^k*2^(256-k) := by rw [← Nat.pow_add,Nat.add_sub_cancel' (Nat.le_of_lt hk)]
  have hov : o = v := by rw [ho,ht,split,Nat.mul_div_cancel_left _ two]
  subst hov
  -- The inverse.
  have e := first odd hm h0
  have e := lift (by decide) e hs1 hu1 h1
  have e := lift (by decide) e hs2 hu2 h2
  have e := lift (by decide) e hs3 hu3 h3
  have e := lift (by decide) e hs4 hu4 h4
  have e := lift (by decide) e hs5 hu5 h5
  have inverse : o*i6 % modulus = 1 := lift (by decide) e hs6 hu6 h6
  clear e
  -- The factor `2^(256-k)`.
  have hg : g = 2^(256-k) % modulus := by
    have hn' : n' = (2^(256-k)-1)*2^k := by
      rw [hn',ht,Nat.sub_mul,Nat.one_mul,Nat.mul_comm (2^(256-k)),← cut,Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.sub_lt (by decide) two)]
    rw [hg,hp,hn',ht,Nat.mul_div_cancel _ two,Nat.sub_add_cancel (Nat.two_pow_pos _)]
  -- The dividend without its remainder.
  have rl : r < modulus := Nat.lt_trans (rem ▸ Nat.mod_lt _ pos) hd
  have rv : r ≤ modulus*h+l := rem ▸ Nat.mod_le _ _
  have whole : modulus*a+c = modulus*h+l-r := by
    have hh : h < modulus := Nat.lt_trans fits hd
    subst hb ha hc
    clear hg cut inverse hy hw hm hs1 hu1 h1 hs2 hu2 h2 hs3 hu3 h3 hs4 hu4 h4 hs5 hu5 h5 hs6 hu6 h6 hq h0 hn'
      hp hc' ho split bit two rem fits
    unfold flag
    simp only [modulus,Nat.reducePow] at *
    split <;> omega
  have exactly : modulus*a+c = (modulus*h+l)/d*o*2^k := by
    have := Nat.div_add_mod (modulus*h+l) d
    rw [whole,← rem,show (modulus*h+l) - (modulus*h+l)%d = d*((modulus*h+l)/d) by omega]
    calc d*((modulus*h+l)/d) = (2^k*o)*((modulus*h+l)/d) := by rw [← split]
      _ = _ := by rw [Nat.mul_comm (2^k) o,Nat.mul_assoc,Nat.mul_comm (2^k),← Nat.mul_assoc,Nat.mul_comm o]
  have parts : y % modulus = (modulus*a+c)/2^k % modulus := by
    have low : c/2^k < 2^(256-k) := by
      rw [Nat.div_lt_iff_lt_mul two,Nat.mul_comm,← cut,hc]
      exact Nat.mod_lt _ (by decide)
    have hw : w = 2^(256-k)*(a%2^k) := by
      rw [hw,hg,Nat.mul_mod_mod,cut,Nat.mul_comm a,Nat.mul_comm (2^k),Nat.mul_mod_mul_left]
    rw [hy,hc',ht,hw,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt low,
      show modulus*a+c = c+2^(256-k)*a*2^k by rw [cut]; grind,Nat.add_mul_div_right _ _ two]
    have : 2^(256-k)*a = 2^(256-k)*(a%2^k) + modulus*(a/2^k) := by
      have := Nat.mod_add_div a (2^k)
      rw [cut]
      calc 2^(256-k)*a = 2^(256-k)*(a%2^k+2^k*(a/2^k)) := by rw [this]
        _ = _ := by rw [Nat.mul_add]; grind
    rw [this,← Nat.add_assoc,Nat.add_mul_mod_self_left,Nat.add_comm]
  rw [exactly,Nat.mul_div_cancel _ two] at parts
  have small : (modulus*h+l)/d < modulus := by
    rw [Nat.div_lt_iff_lt_mul pos]
    have := Nat.mul_le_mul_left modulus (Nat.succ_le_of_lt fits)
    rw [Nat.mul_succ] at this
    omega
  rw [hq,← Nat.mod_mul_mod,parts,Nat.mod_mul_mod,Nat.mul_assoc,← Nat.mul_mod_mod,inverse,Nat.mul_one,
    Nat.mod_eq_of_lt small]

/-- What a division leaves is the upper word for the next one. The code takes the product with the quotient away and
looks at the lowest word alone. The quotient is that of `quotient`, with the same operations. -/
theorem left {z s b a c n t o c' n' p g w y m i0 s1 u1 i1 s2 u2 i2 s3 u3 i3 s4 u4 i4 s5 u5 i5 s6 u6 i6 : Nat}
    (hb : b = flag (l < r)) (ha : a = (h+modulus-b)%modulus) (hc : c = (l+modulus-r)%modulus)
    (hn : n = (0+modulus-d)%modulus) (ht : t = d &&& n) (ho : o = d/t) (hc' : c' = c/t)
    (hn' : n' = (0+modulus-t)%modulus) (hp : p = n'/t) (hg : g = (p+1)%modulus)
    (hw : w = a*g%modulus) (hy : y = c' ||| w)
    (hm : m = o*3%modulus) (h0 : i0 = m ^^^ 2)
    (hs1 : s1 = o*i0%modulus) (hu1 : u1 = (2+modulus-s1)%modulus) (h1 : i1 = i0*u1%modulus)
    (hs2 : s2 = o*i1%modulus) (hu2 : u2 = (2+modulus-s2)%modulus) (h2 : i2 = i1*u2%modulus)
    (hs3 : s3 = o*i2%modulus) (hu3 : u3 = (2+modulus-s3)%modulus) (h3 : i3 = i2*u3%modulus)
    (hs4 : s4 = o*i3%modulus) (hu4 : u4 = (2+modulus-s4)%modulus) (h4 : i4 = i3*u4%modulus)
    (hs5 : s5 = o*i4%modulus) (hu5 : u5 = (2+modulus-s5)%modulus) (h5 : i5 = i4*u5%modulus)
    (hs6 : s6 = o*i5%modulus) (hu6 : u6 = (2+modulus-s6)%modulus) (h6 : i6 = i5*u6%modulus)
    (hq : q = y*i6%modulus)
    (hz : z = d*q%modulus) (hs : s = (l+modulus-z)%modulus)
    (pos : 0 < d) (hd : d < modulus) (hl : l < modulus) (fits : h < d)
    (rem : (modulus*h+l)%d = r) : s = (modulus*h+l)%d := by
  have e := quotient hb ha hc hn ht ho hc' hn' hp hg hw hy hm h0 hs1 hu1 h1 hs2 hu2 h2 hs3 hu3 h3 hs4 hu4 h4 hs5 hu5 h5 hs6 hu6 h6 hq pos hd hl fits rem
  have whole := Nat.div_add_mod (modulus*h+l) d
  have small := Nat.mod_lt (modulus*h+l) pos
  rw [hs,hz,e]
  clear hb ha hc hn ht ho hc' hn' hp hg hw hy hm h0 hs1 hu1 h1 hs2 hu2 h2 hs3 hu3 h3 hs4 hu4 h4 hs5 hu5 h5 hs6 hu6 h6 hq hz hs e rem
  generalize d*((modulus*h+l)/d) = p at *
  generalize (modulus*h+l)%d = r at *
  simp only [modulus,Nat.reducePow] at *
  omega

/-- The same for one word. -/
theorem left_word {z s : Nat} (hq : q = l/d) (hz : z = d*q%modulus) (hs : s = (l+modulus-z)%modulus)
    (pos : 0 < d) (hl : l < modulus) : s = l%d := by
  have whole := Nat.div_add_mod l d
  have small := Nat.mod_lt l pos
  rw [hs,hz,hq]
  clear hz hs hq
  generalize d*(l/d) = p at *
  generalize l%d = r at *
  simp only [modulus,Nat.reducePow] at *
  omega

/-- ADDMOD combines the low word with the high word's residue without wrapping the sum. -/
theorem remainderSum {z m : Nat}
    (hz : z = if d = 0 then 0 else modulus%d)
    (hm : m = if d = 0 then 0 else h*z%d)
    (hq : q = if d = 0 then 0 else (m+l)%d) (pos : 0 < d) :
    q = (modulus*h+l)%d := by
  rw [ite_eq_right (Nat.ne_of_gt pos)] at hz hm hq
  rw [hq,hm,hz,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mul_comm h]

/-- The remainder through `2^256 % d`, for machines without a double-word dividend. -/
theorem remainder {x a z m k s c' c p : Nat}
    (hx : x = if d = 0 then 0 else (modulus-1)%d) (ha : a = (x+1)%modulus)
    (hz : z = if d = 0 then 0 else a%d) (hm : m = if d = 0 then 0 else h*z%d)
    (hk : k = if d = 0 then 0 else l%d) (hr : r = (d+modulus-m)%modulus) (hs : s = (m+k)%modulus)
    (hc' : c' = flag (k < r)) (hc : c = flag (c' = 0)) (hp : p = d*c%modulus)
    (hq : q = (s+modulus-p)%modulus) (pos : 0 < d) (hd : d < modulus) :
    q = (modulus*h+l)%d := by
  rw [ite_eq_right (Nat.ne_of_gt pos)] at hx hz hm hk
  have xl : x < d := hx ▸ Nat.mod_lt _ pos
  have zv : z = modulus % d := by
    rw [hz,ha,Nat.mod_eq_of_lt (show x+1 < modulus by omega),hx,Nat.mod_add_mod]
    rfl
  have value : (modulus*h+l)%d = (m+k)%d := by
    rw [hm,hk,zv,Nat.mul_mod_mod,← Nat.add_mod,Nat.mul_comm]
  have ml : m < d := hm ▸ Nat.mod_lt _ pos
  have kl : k < d := hk ▸ Nat.mod_lt _ pos
  rw [value]
  clear hx hz hm hk ha value zv xl
  have hr : r = d-m := by rw [hr]; simp only [modulus,Nat.reducePow] at *; omega
  subst hc' hc hr
  by_cases over : k < d-m
  · have hp : p = 0 := by rw [hp]; simp [flag,over]
    rw [hq,hp,hs]
    rw [Nat.mod_eq_of_lt (show m+k < d by omega)]
    simp only [modulus,Nat.reducePow] at *
    omega
  · have hp : p = d := by rw [hp]; simp only [flag,over,ite_false,ite_true,Nat.mul_one]; exact Nat.mod_eq_of_lt hd
    rw [hq,hp,hs]
    rw [Nat.mod_eq_sub_mod (show d ≤ m+k by omega),Nat.mod_eq_of_lt (show m+k-d < d by omega)]
    simp only [modulus,Nat.reducePow] at *
    omega

/-- The same with the comparison in its shortest form. -/
theorem remainder' {x a z m k s c p : Nat}
    (hx : x = if d = 0 then 0 else (modulus-1)%d) (ha : a = (x+1)%modulus)
    (hz : z = if d = 0 then 0 else a%d) (hm : m = if d = 0 then 0 else h*z%d)
    (hk : k = if d = 0 then 0 else l%d) (hr : r = (d+modulus-m)%modulus) (hs : s = (m+k)%modulus)
    (hc : c = flag (r ≤ k)) (hp : p = d*c%modulus)
    (hq : q = (s+modulus-p)%modulus) (pos : 0 < d) (hd : d < modulus) :
    q = (modulus*h+l)%d :=
  remainder hx ha hz hm hk hr hs rfl (by rw [hc]; unfold flag; split <;> split <;> split <;> simp_all <;> omega) hp hq pos hd

end

end Hence.Core.Math.Exact
