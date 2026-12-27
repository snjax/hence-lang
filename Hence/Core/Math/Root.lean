import Hence.EVM.Wide
import Hence.Core.Math.Quadratic

/-!
The root of any word by seven steps `(x + n/x)/2` without a loop.

The code finds the highest group of four bits that is not zero and starts at a power of two between half the root and
twice the root. The first step from there ends at most a quarter above the root, and every further step doubles the
number of correct bits. The last theorem lists the operations of the code, see `Math/Exact.lean`.
-/
namespace Hence.Core.Math.Babylon
open EVM

/-- `b` is the place of the highest group of `2^i` bits of `n` that is not zero. -/
structure Group (n b i : Nat) : Prop where
  small : n >>> b < 2^(2^i)
  some : b = 0 ∨ 1 ≤ n >>> b
  even : b % 2^i = 0
  fits : b + 2^i ≤ 256

theorem Group.first {n : Nat} (h : n < modulus) : Group n 0 8 := ⟨by simpa using h,.inl rfl,by decide,by decide⟩

/-- One comparison halves the group. -/
theorem Group.next {n b b' c i : Nat} (g : Group n b (i+1)) (hi : i < 8)
    (hc : c = flag (2^(2^i)-1 < n >>> b) <<< i % modulus) (hb : b' = b ||| c) : Group n b' i := by
  have pi : 0 < 2^i := Nat.two_pow_pos i
  have two : 2^(i+1) = 2^i + 2^i := by rw [Nat.pow_succ]; omega
  have below : 2^i < modulus := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hi) (by decide)
  obtain ⟨small,some,even,fits⟩ := g
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero even
  have or (x : Nat) (h : x < 2^(i+1)) : b ||| x = b + x := by rw [ha]; exact (Nat.two_pow_add_eq_or_of_lt h a).symm
  have half : b % 2^i = 0 := by rw [ha,two,← Nat.two_mul,Nat.mul_assoc,Nat.mul_left_comm]; exact Nat.mul_mod_right _ _
  by_cases big : 2^(2^i)-1 < n >>> b
  · have hc : c = 2^i := by rw [hc,flag,ite_eq_left big,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt below]
    rw [hc,or _ (by omega)] at hb
    subst hb
    have e : n >>> (b+2^i) = (n >>> b)/2^(2^i) := by rw [Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (n >>> b)]
    refine ⟨?_,.inr ?_,?_,by omega⟩
    · rw [e]
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add,← two]; exact small
    · rw [e]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    · rw [Nat.add_mod_right]; exact half
  · have hc : c = 0 := by rw [hc,flag,ite_eq_right big,Nat.zero_shiftLeft,Nat.zero_mod]
    rw [hc,Nat.or_zero] at hb
    subst hb
    have := Nat.two_pow_pos (2^i)
    exact ⟨by omega,some,half,by omega⟩

theorem root_le {n x : Nat} (h : x*x ≤ n) : x ≤ root n := by
  apply Nat.le_of_not_lt
  intro lt
  have := (root_spec n).2
  have := Nat.mul_le_mul lt lt
  simp only [Nat.succ_eq_add_one] at this
  omega

theorem root_lt {n x : Nat} (h : n < x*x) : root n < x := by
  apply Nat.lt_of_not_le
  intro le
  have := (root_spec n).1
  have := Nat.mul_le_mul le le
  omega

theorem root_le_step {n x : Nat} (pos : 0 < x) : root n ≤ step n x := Nat.le_of_lt_succ (root_lt (above pos))

/-- The first step from a power of two near the root. -/
theorem near {n H : Nat} (low : H*H ≤ n) (high : n < 4*H*(4*H)) : 4*(step n (2*H) - root n) ≤ root n + 5 := by
  have pos : 0 < H := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp at high
  have a := root_le low
  have b := root_lt high
  have top := (root_spec n).2
  generalize root n = r at *
  have le := Nat.mul_div_le n (2*H)
  have two : 2*step n (2*H) ≤ 2*H + n/(2*H) := by unfold step; omega
  generalize n/(2*H) = q at *
  generalize step n (2*H) = x at *
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le a)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt b)
  simp only [Nat.succ_eq_add_one] at hu hv
  -- with R = r+1: 4*H*H + R*R + u*v = 5*R*H
  have key : 4*(H*H) + (r+1)*(r+1) + u*v = 5*((r+1)*H) := by
    rw [hu] at hv ⊢
    have hv : v = 3*H - u := by omega
    have le : u ≤ 3*H := by omega
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le le
    have hv : v = w := by omega
    subst hv
    have e : u*(u+v) = u*(3*H) := by rw [hw]
    rw [Nat.mul_add,Nat.mul_left_comm] at e
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm u H] at e ⊢
    omega
  have : H*(4*H+2*q) < H*(5*(r+1)) := by
    have e1 : H*(4*H+2*q) = 4*(H*H) + 2*H*q := by rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm H 2 q,Nat.mul_assoc]
    have e2 : H*(5*(r+1)) = 5*((r+1)*H) := by rw [Nat.mul_left_comm,Nat.mul_comm H]
    rw [e1,e2]
    omega
  have := Nat.lt_of_mul_lt_mul_left this
  omega

/-- A step doubles the number of correct bits, up to a small constant. -/
theorem doubles {n x j c c' : Nat} (pos : 0 < x) (le : root n ≤ x) (near : (x-root n)*2^j ≤ root n + c)
    (more : root n*(2*c) + c*c ≤ root n*c') (some : 0 < root n) :
    step n x - root n ≤ 1 ∨ (step n x - root n)*2^(2*j) ≤ root n + c' := by
  have sq := squares pos (root_spec n).2 le
  rcases Nat.lt_or_ge (step n x - root n) 2 with h | h
  · exact .inl (by omega)
  refine .inr ?_
  generalize step n x - root n = d at *
  generalize x - root n = e at *
  generalize root n = r at *
  have a : r*d ≤ e*e := by
    have := Nat.mul_le_mul_left r h
    omega
  have b := Nat.mul_le_mul near near
  have s : e*2^j*(e*2^j) = e*e*2^(2*j) := by rw [Nat.two_mul,Nat.pow_add]; ac_rfl
  rw [s,square_add] at b
  have t := Nat.le_trans (Nat.mul_le_mul_right (2^(2*j)) a) b
  apply Nat.le_of_mul_le_mul_left _ some
  rw [← Nat.mul_assoc,Nat.mul_add]
  rw [Nat.mul_left_comm r 2 c] at more
  omega

/-- The number is the root or one more. -/
def Done (n x : Nat) : Prop := root n ≤ x ∧ x ≤ root n + 1

theorem Done.next {n x : Nat} (some : 0 < root n) (d : Done n x) : Done n (step n x) := by
  have pos : 0 < x := Nat.lt_of_lt_of_le some d.1
  refine ⟨root_le_step pos,?_⟩
  rcases Nat.lt_or_ge (root n) x with h | h
  · have := halves (root_spec n).2 h; have := d.2; omega
  · have e : x = root n := Nat.le_antisymm h d.1
    subst e
    have := (root_spec n).2
    have : n/root n ≤ root n + 2 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul some]
      simp only [Nat.add_mul,Nat.mul_add,Nat.succ_eq_add_one] at this ⊢
      omega
    unfold step; omega

/-- `j` correct bits. -/
def Bits (n x j c : Nat) : Prop := root n ≤ x ∧ (x ≤ root n + 1 ∨ (x-root n)*2^j ≤ root n + c)

theorem Bits.next {n x j c c' : Nat} (b : Bits n x j c) (more : root n*(2*c) + c*c ≤ root n*c') (some : 0 < root n) :
    Bits n (step n x) (2*j) c' := by
  have pos : 0 < x := Nat.lt_of_lt_of_le some b.1
  refine ⟨root_le_step pos,?_⟩
  rcases b.2 with h | h
  · exact .inl (Done.next some ⟨b.1,h⟩).2
  · rcases doubles pos b.1 h more some with h | h
    · exact .inl (by omega)
    · exact .inr h

theorem Bits.done {n x j c : Nat} (b : Bits n x j c) (small : root n + c < 2*2^j) : Done n x := by
  refine ⟨b.1,?_⟩
  rcases b.2 with h | h
  · exact h
  · have : (x-root n)*2^j < 2*2^j := Nat.lt_of_le_of_lt h small
    have := Nat.lt_of_mul_lt_mul_right this
    omega

/-- Seven steps. -/
def seven (n y : Nat) : Nat := step n (step n (step n (step n (step n (step n (step n y))))))

private theorem small_seven : ∀ n < 25, ∀ H < 5, H*H ≤ n → n < 4*H*(4*H) → root n ≤ seven n (2*H) ∧ seven n (2*H) ≤ root n + 1 := by
  decide

theorem seven_near {n H : Nat} (word : n < modulus) (low : H*H ≤ n) (high : n < 4*H*(4*H)) : Done n (seven n (2*H)) := by
  rcases Nat.lt_or_ge n 25 with h | h
  · apply small_seven n h H _ low high
    apply Nat.lt_of_not_le
    intro five
    have := Nat.mul_le_mul five five
    omega
  have five : 5 ≤ root n := root_le h
  have some : 0 < root n := by omega
  have pos : 0 < 2*H := by
    apply Nat.pos_of_ne_zero
    intro z
    have : H = 0 := by omega
    subst this
    simp at high
  have start := near low high
  have over := root_le_step (n := n) pos
  have small : root n < 2^128 := root_lt (Nat.lt_of_lt_of_eq word (by decide))
  unfold seven
  rcases Nat.lt_or_ge (root n) (2^16) with h | h
  · have b : Bits n (step n (2*H)) 1 0 := ⟨over,.inr (by omega)⟩
    have b := (((b.next (c' := 0) (by omega) some).next (c' := 0) (by omega) some).next (c' := 0) (by omega) some).next (c' := 0) (by omega) some
    exact ((b.done (by omega)).next some).next some
  · have b : Bits n (step n (2*H)) 2 5 := ⟨over,.inr (by omega)⟩
    have b := ((b.next (c' := 11) (by omega) some).next (c' := 23) (by omega) some).next (c' := 47) (by omega) some
    have b := ((b.next (c' := 95) (by omega) some).next (c' := 191) (by omega) some).next (c' := 383) (by omega) some
    exact b.done (by omega)

/-- The last comparison. -/
theorem Done.last {n x : Nat} (d : Done n x) : x - flag (n/x < x) = root n := by
  have low := (root_spec n).1
  have high := (root_spec n).2
  rcases Nat.lt_or_ge (root n) x with h | h
  · have e : x = root n + 1 := Nat.le_antisymm d.2 h
    have : n/x < x := by rw [Nat.div_lt_iff_lt_mul (by omega),e]; exact high
    rw [flag,ite_eq_left this]; omega
  · have e : x = root n := Nat.le_antisymm h d.1
    have : ¬ n/x < x := by
      rcases Nat.eq_zero_or_pos x with z | pos
      · subst z; omega
      · exact Nat.not_lt.mpr ((Nat.le_div_iff_mul_le pos).mpr (by rw [e]; exact low))
    rw [flag,ite_eq_right this]; omega

/-- A step in words. The sum stays a word because the number is not far below the root. -/
theorem word_step {n x q s y : Nat} (hq : q = n/x) (hs : s = (x+q) % modulus) (hy : y = s >>> 1) (top : n < (x+1)*(x+1)) (small : x < 2^200) :
    y = step n x ∧ n < (y+1)*(y+1) ∧ y ≤ x+1 := by
  have quot : n/x ≤ x+2 := by
    rcases Nat.eq_zero_or_pos x with z | pos
    · subst z; simp
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul pos]
      simp only [Nat.add_mul,Nat.mul_add,Nat.succ_eq_add_one] at top ⊢
      omega
  have big : 2^200+(2^200+2) < modulus := by decide
  have e : y = step n x := by rw [hy,hs,hq,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]; rfl
  refine ⟨e,?_,by rw [e]; unfold step; omega⟩
  rcases Nat.eq_zero_or_pos x with z | pos
  · subst z
    have : n = 0 := by omega
    subst this
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · rw [e]; exact above pos

/-- The value of the code. It stays closed, as the equations of `root` count down from the number. -/
@[irreducible] def floor (n : Nat) : Nat := root n
theorem floor_eq (n : Nat) : floor n = root n := by unfold floor; rfl
theorem floor_spec (n : Nat) : floor n*floor n ≤ n ∧ n < (floor n + 1)*(floor n + 1) := floor_eq n ▸ root_spec n
theorem floor_top (n : Nat) : Top (fun z => z*z ≤ n) (floor n) := fun _ h => floor_eq n ▸ root_le h

/-- The operations of the code for the root of a word. -/
theorem code {n t7 b7 v6 t6 d6 b6 v5 t5 d5 b5 v4 t4 d4 b4 v3 t3 d3 b3 v2 t2 d2 b2 h k x0 q0 s0 x1 q1 s1 x2 q2 s2 x3 q3 s3 x4 q4 s4 x5 q5 s5 x6 q6 s6 x7 q7 w r : Nat}
    (f7 : t7 = flag (340282366920938463463374607431768211455 < n)) (c7 : b7 = t7 <<< 7 % modulus)
    (u6 : v6 = n >>> b7) (f6 : t6 = flag (18446744073709551615 < v6)) (c6 : d6 = t6 <<< 6 % modulus)
    (o6 : b6 = b7 ||| d6) (u5 : v5 = n >>> b6) (f5 : t5 = flag (4294967295 < v5)) (c5 : d5 = t5 <<< 5 % modulus)
    (o5 : b5 = b6 ||| d5) (u4 : v4 = n >>> b5) (f4 : t4 = flag (65535 < v4)) (c4 : d4 = t4 <<< 4 % modulus)
    (o4 : b4 = b5 ||| d4) (u3 : v3 = n >>> b4) (f3 : t3 = flag (255 < v3)) (c3 : d3 = t3 <<< 3 % modulus)
    (o3 : b3 = b4 ||| d3) (u2 : v2 = n >>> b3) (f2 : t2 = flag (15 < v2)) (c2 : d2 = t2 <<< 2 % modulus)
    (o2 : b2 = b3 ||| d2) (hh : h = b2 >>> 1) (hk : k = (h+1) % modulus)
    (hy : x0 = if k < 256 then 1 <<< k % modulus else 0) (hq0 : q0 = n/x0) (hs0 : s0 = (x0+q0) % modulus)
    (hx1 : x1 = s0 >>> 1) (hq1 : q1 = n/x1) (hs1 : s1 = (x1+q1) % modulus) (hx2 : x2 = s1 >>> 1) (hq2 : q2 = n/x2)
    (hs2 : s2 = (x2+q2) % modulus) (hx3 : x3 = s2 >>> 1) (hq3 : q3 = n/x3) (hs3 : s3 = (x3+q3) % modulus)
    (hx4 : x4 = s3 >>> 1) (hq4 : q4 = n/x4) (hs4 : s4 = (x4+q4) % modulus) (hx5 : x5 = s4 >>> 1) (hq5 : q5 = n/x5)
    (hs5 : s5 = (x5+q5) % modulus) (hx6 : x6 = s5 >>> 1) (hq6 : q6 = n/x6) (hs6 : s6 = (x6+q6) % modulus)
    (hx7 : x7 = s6 >>> 1) (hq7 : q7 = n/x7) (hw : w = flag (q7 < x7)) (hr : r = (x7+modulus-w) % modulus)
    (word : n < modulus) :
    r = floor n := by
  rw [floor_eq]
  have g := Group.first word
  have g := g.next (by decide) (hb := (Nat.zero_or b7).symm) (by rw [c7,f7,Nat.shiftRight_zero])
  have g := g.next (by decide) (hb := o6) (by rw [c6,f6,u6])
  have g := g.next (by decide) (hb := o5) (by rw [c5,f5,u5])
  have g := g.next (by decide) (hb := o4) (by rw [c4,f4,u4])
  have g := g.next (by decide) (hb := o3) (by rw [c3,f3,u3])
  have g := g.next (by decide) (hb := o2) (by rw [c2,f2,u2])
  obtain ⟨small,some,even,fits⟩ := g
  have hh : h = b2/2 := by rw [hh,Nat.shiftRight_eq_div_pow]
  have hk : k = h+1 := by rw [hk,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : h+1 < 256) (by decide))]
  have lt : k ≤ 127 := by omega
  have hy : x0 = 2*2^h := by
    rw [hy,ite_eq_left (by omega),Nat.shiftLeft_eq,Nat.one_mul,hk,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (hk ▸ lt)) (by decide)),Nat.pow_succ,Nat.mul_comm]
  have square : 2^h*2^h = 2^b2 := by rw [← Nat.pow_add]; congr 1; omega
  have small : n < 4*2^h*(4*2^h) := by
    rw [Nat.shiftRight_eq_div_pow] at small
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b2)).mp small
    have e : 4*2^h*(4*2^h) = 16*(2^h*2^h) := by rw [Nat.mul_mul_mul_comm]
    rw [e,square]; exact this
  have size : 2^h ≤ 2^126 := Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.two_pow_pos h
  -- the first step
  have e1 : x1 = step n x0 := by
    have : n/x0 < 8*2^h := by
      rw [Nat.div_lt_iff_lt_mul (by omega),hy]
      have : 8*2^h*(2*2^h) = 4*2^h*(4*2^h) := by rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 4]
      omega
    have big : 10*2^126 < modulus := by decide
    rw [hx1,hs0,hq0,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]; rfl
  have t1 : n < (x1+1)*(x1+1) := by rw [e1]; exact above (by omega)
  have l1 : x1 < 2^199 := by
    have : n/x0 < 8*2^h := by
      rw [Nat.div_lt_iff_lt_mul (by omega),hy]
      have : 8*2^h*(2*2^h) = 4*2^h*(4*2^h) := by rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 4]
      omega
    rw [e1]; unfold step; omega
  obtain ⟨e2,t2',l2⟩ := word_step hq1 hs1 hx2 t1 (by omega)
  obtain ⟨e3,t3',l3⟩ := word_step hq2 hs2 hx3 t2' (by omega)
  obtain ⟨e4,t4',l4⟩ := word_step hq3 hs3 hx4 t3' (by omega)
  obtain ⟨e5,t5',l5⟩ := word_step hq4 hs4 hx5 t4' (by omega)
  obtain ⟨e6,t6',l6⟩ := word_step hq5 hs5 hx6 t5' (by omega)
  obtain ⟨e7,t7',l7⟩ := word_step hq6 hs6 hx7 t6' (by omega)
  have e : x7 = seven n (2*2^h) := by rw [e7,e6,e5,e4,e3,e2,e1,hy]; rfl
  have d : Done n x7 := by
    rw [e]
    rcases Nat.eq_zero_or_pos n with z | pos
    · have : b2 = 0 := some.resolve_right (by rw [z,Nat.zero_shiftRight]; decide)
      have : h = 0 := by omega
      subst this z
      constructor <;> decide
    · refine seven_near word ?_ small
      rw [square]
      rcases some with z | some
      · rw [z]; exact pos
      · rw [Nat.shiftRight_eq_div_pow] at some
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos b2)).mp some
        omega
  have l := d.last
  have : w ≤ x7 := by
    rw [hw,flag]
    split
    · rename_i h; exact Nat.zero_lt_of_lt h
    · exact Nat.zero_le _
  have big : 2^201 < modulus := by decide
  rw [hr,Nat.sub_add_comm this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),hw,hq7]
  exact l

end Hence.Core.Math.Babylon
