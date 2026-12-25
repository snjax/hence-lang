import Hence.Core.Math

/-!
Rules for word terms in machine form. The first group removes a modulus once bounds are known.
Bounds are literals, and every comparison of literals is a Boolean evaluated by the kernel.
-/
namespace Hence.Core.Tactic
open EVM

variable (m a b c d A B C : Nat)

/-! ### Results without wrapping -/

theorem word_add (h : a+b < m) : (a+b)%m = a+b := Nat.mod_eq_of_lt h
theorem word_mul (h : a*b < m) : (a*b)%m = a*b := Nat.mod_eq_of_lt h
theorem word_small (h : a < m) : a%m = a := Nat.mod_eq_of_lt h
theorem word_sub (le : b ≤ a) (h : a < m) : (a+m-b)%m = a-b := by
  rw [show a+m-b = a-b+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
/-- The same when `a+m` is one literal `k`. -/
theorem word_sub_from {m k a b : Nat} (hk : Nat.beq (a+m) k = true) (le : b ≤ a) (h : a < m) : (k-b)%m = a-b := by
  rw [← Nat.eq_of_beq_eq_true hk]; exact word_sub m a b le h
/-- Without a borrow the wrap of a difference adds nothing, however large the numbers are. -/
theorem wrap_sub (le : b ≤ a) : (a+m-b)%m = (a-b)%m := by
  rw [show a+m-b = a-b+m by omega,Nat.add_mod_right]
theorem wrap_sub' (le : b ≤ a) : (m+a-b)%m = (a-b)%m := by rw [Nat.add_comm]; exact wrap_sub m a b le
/-- A number and a literal are subtracted, and the literal has become one with the modulus. -/
theorem wrap_both {k : Nat} (hk : k ≤ m) (le : b+(m-k) ≤ a) : (k+a-b)%m = (a-(b+(m-k)))%m := by
  rw [show k+a-b = a-(b+(m-k))+m by omega,Nat.add_mod_right]
theorem wrap_both' {k : Nat} (hk : k ≤ m) (le : b+(m-k) ≤ a) : (a+k-b)%m = (a-(b+(m-k)))%m := by
  rw [Nat.add_comm a]; exact wrap_both m a b hk le
theorem word_sub_lit (hk : b ≤ m) (le : m-b ≤ a) (h : a < m) : (a+b)%m = a-(m-b) := by
  have := word_sub m a (m-b) le h
  rwa [show a+m-(m-b) = a+b by omega] at this
/-- The low word of a longer number less a literal. -/
theorem low_sub_lit (hk : b ≤ m) (le : m-b ≤ a) : (a+b)%m = (a-(m-b))%m := by
  rw [show a+b = a-(m-b)+m by omega,Nat.add_mod_right]
theorem low_sub_lit' (hk : b ≤ m) (le : m-b ≤ a) : (b+a)%m = (a-(m-b))%m := by
  rw [Nat.add_comm]; exact low_sub_lit m a b hk le
theorem word_shl (n : Nat) (hn : Nat.blt n 256 = true) :
    (if n < 256 then (a <<< n)%m else 0) = (a*2^n)%m := by
  have : n < 256 := Nat.blt_eq.mp hn
  rw [ite_eq_left this,Nat.shiftLeft_eq]
theorem word_shr (n : Nat) : a >>> n = a/2^n := Nat.shiftRight_eq_div_pow a n
theorem word_mod (h : 0 < b) : (if b = 0 then 0 else a%b) = a%b := ite_eq_right (by omega)
theorem word_mask (n : Nat) (h : b = 2^n-1) : a &&& b = a%2^n := by
  subst h; exact Nat.and_two_pow_sub_one_eq_mod a n
theorem word_mask' (n : Nat) (h : b = 2^n-1) : b &&& a = a%2^n := by
  rw [Nat.and_comm]; exact word_mask a b n h

/-! ### Conditions -/

theorem flag_eq_zero (p : Prop) [Decidable p] : (flag p = 0) = ¬p := by
  unfold flag; split <;> simp_all
theorem flag_eq_one (p : Prop) [Decidable p] : (flag p = 1) = p := by
  unfold flag; split <;> simp_all
theorem zero_eq_flag (p : Prop) [Decidable p] : (0 = flag p) = ¬p := by
  rw [show (0 = flag p) = (flag p = 0) from propext eq_comm,flag_eq_zero]
theorem flag_or (p q : Prop) [Decidable p] [Decidable q] : flag p ||| flag q = flag (p ∨ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
theorem flag_and (p q : Prop) [Decidable p] [Decidable q] : flag p &&& flag q = flag (p ∧ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
theorem flag_xor (p q : Prop) [Decidable p] [Decidable q] : flag p ^^^ flag q = flag (¬(p ↔ q)) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
theorem flag_eq_flag (p q : Prop) [Decidable p] [Decidable q] : (flag p = flag q) = (p ↔ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
theorem ite_flag_zero {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if flag p = 0 then x else y) = if p then y else x := by
  unfold flag; by_cases p <;> simp_all
theorem flag_true (p : Prop) [Decidable p] (h : p) : flag p = 1 := ite_eq_left h
theorem flag_false (p : Prop) [Decidable p] (h : ¬p) : flag p = 0 := ite_eq_right h

/-! ### Double words. `N/m` and `N%m` are the canonical halves of `N`. -/

/-- The high half from MULMOD with the largest word. -/
theorem word_high (x y : Nat) (hx : x < modulus) (hy : y < modulus) :
    ((x*y%(modulus-1) + modulus - x*y%modulus)%modulus + modulus -
      flag (x*y%(modulus-1) < x*y%modulus))%modulus = x*y/modulus :=
  Wide.high_eq hx hy

theorem word_high' (x y lo : Nat) (hx : x < modulus) (hy : y < modulus) (low : x*y%modulus = lo) :
    ((x*y%(modulus-1) + modulus - lo)%modulus + modulus -
      flag (x*y%(modulus-1) < lo))%modulus = x*y/modulus := by
  subst low; exact word_high x y hx hy

theorem mod_eq_of_eq (m a b : Nat) (h : a = b) : a%m = b%m := by rw [h]

theorem low_add : (a%m + b%m)%m = (a+b)%m := (Nat.add_mod a b m).symm
theorem low_add_left : (a%m + b)%m = (a+b)%m := Nat.mod_add_mod a m b
theorem low_add_right : (a + b%m)%m = (a+b)%m := Nat.add_mod_mod ..
theorem low_mul : (a%m * (b%m))%m = (a*b)%m := (Nat.mul_mod a b m).symm
theorem low_mul_left : (a%m * b)%m = (a*b)%m := Nat.mod_mul_mod a b m
theorem low_mul_right : (a * (b%m))%m = (a*b)%m := Nat.mul_mod_mod ..
theorem low_low : a%m%m = a%m := Nat.mod_mod a m

private theorem split (m a : Nat) : ∃ q r, a = r + m*q ∧ a/m = q ∧ a%m = r :=
  ⟨_,_,(Nat.mod_add_div a m).symm,rfl,rfl⟩

theorem low_sub (pos : 0 < m) (le : b ≤ a) : (a%m + m - b%m)%m = (a-b)%m := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  have hb := Nat.mod_lt b pos
  rw [Nat.add_sub_cancel_left]
  have : ((b+c)%m + m - b%m) % m = (b+c + (m - b%m)) % m := by
    rw [Nat.add_sub_assoc (Nat.le_of_lt hb),Nat.mod_add_mod]
  rw [this]
  have e := Nat.mod_add_div b m
  have : b+c+(m-b%m) = c + m*(b/m+1) := by rw [Nat.mul_add]; omega
  rw [this,Nat.add_mul_mod_self_left]

/-- The high half of a difference: minus the borrow. -/
theorem high_sub (pos : 0 < m) (le : b ≤ a) (fit : a < m*m) :
    ((a/m + m - b/m)%m + m - flag (a%m < b%m))%m = (a-b)/m := by
  obtain ⟨p,r,ha,ea,ra⟩ := split m a
  obtain ⟨q,s,hb,eb,rb⟩ := split m b
  have hr : r < m := ra ▸ Nat.mod_lt a pos
  have hs : s < m := rb ▸ Nat.mod_lt b pos
  rw [ea,eb,ra,rb]
  have hp : p < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := m); omega
  have qp : q ≤ p := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [Nat.mul_succ]; omega
  rw [word_sub m p q qp hp]
  unfold flag
  split
  · next lt =>
    have : q < p := by
      apply Nat.lt_of_le_of_ne qp
      rintro rfl; omega
    rw [word_sub m _ _ (by omega) (by omega)]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_lt this
    have : a-b = (r+m-s) + m*u := by
      rw [ha,hb]; have : m*(q+u+1) = m*q+m*u+m := by grind
      omega
    rw [this,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]; omega
  · next ge =>
    rw [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le qp
    have : a-b = (r-s) + m*u := by
      rw [ha,hb,Nat.mul_add]; omega
    rw [this,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]; omega

/-- The high half of a sum: plus the carry. -/
theorem high_add (pos : 0 < m) (fit : a+b < m*m) :
    ((a/m + b/m)%m + flag ((a+b)%m < a%m))%m = (a+b)/m := by
  obtain ⟨p,r,ha,ea,ra⟩ := split m a
  obtain ⟨q,s,hb,eb,rb⟩ := split m b
  have hr : r < m := ra ▸ Nat.mod_lt a pos
  have hs : s < m := rb ▸ Nat.mod_lt b pos
  rw [ea,eb,ra]
  have sum : a+b = (r+s) + m*(p+q) := by rw [ha,hb,Nat.mul_add]; omega
  have lim : p+q < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := m); omega
  rw [Nat.mod_eq_of_lt lim,sum,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos]
  have whole : (r+s)/m + (p+q) < m := by
    rw [← Nat.add_mul_div_left _ _ pos,← sum]
    exact (Nat.div_lt_iff_lt_mul pos).mpr fit
  unfold flag
  by_cases c : r+s < m
  · rw [Nat.mod_eq_of_lt c,ite_eq_right (by omega),Nat.div_eq_of_lt c,Nat.add_zero,Nat.zero_add,
      Nat.mod_eq_of_lt lim]
  · have : (r+s)%m = r+s-m := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have one : (r+s)/m = 1 := by
      rw [show r+s = (r+s-m) + m*1 by omega,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]
    rw [this,ite_eq_left (by omega),one]
    rw [one] at whole
    rw [Nat.add_comm (p+q),Nat.mod_eq_of_lt whole]

/-- A shift of a double word into one word. -/
theorem word_shift (s : Nat) (hs : Nat.blt s 256 = true) (N : Nat) (fit : N/2^s < modulus) :
    ((N/modulus*2^(256-s))%modulus ||| N%modulus/2^s) = N/2^s := by
  have := Core.Math.Wide.shift (h := N/modulus) (l := N%modulus) (Nat.blt_eq.mp hs)
    (Nat.mod_lt _ (by decide)) (by unfold Core.Math.Wide.value; rwa [Nat.mod_add_div])
  unfold Core.Math.Wide.value at this
  rwa [Nat.mod_add_div] at this

/-- A sum of upper words is zero, such as the carries of a sum with all its parts below one word. -/
theorem sum_zero (x y : Nat) : (x+y = 0) = (x = 0 ∧ y = 0) := propext Nat.add_eq_zero_iff

theorem product_zero (a b : Nat) : (a*b = 0) = (a = 0 ∨ b = 0) := propext Nat.mul_eq_zero

theorem div_eq_zero (pos : 0 < m) : (a/m = 0) = (a < m) :=
  propext (Nat.div_eq_zero_iff_lt pos)

/-! ### Bounds with literal limits -/

theorem hi_lit (h : Nat.ble a A = true) : a ≤ A := Nat.le_of_ble_eq_true h
theorem hi_trans (h : a ≤ b) (g : b ≤ B) : a ≤ B := Nat.le_trans h g
theorem hi_add (h : a ≤ A) (g : b ≤ B) (e : Nat.ble (A+B) C = true) : a+b ≤ C :=
  Nat.le_trans (Nat.add_le_add h g) (Nat.le_of_ble_eq_true e)
theorem hi_mul (h : a ≤ A) (g : b ≤ B) (e : Nat.ble (A*B) C = true) : a*b ≤ C :=
  Nat.le_trans (Nat.mul_le_mul h g) (Nat.le_of_ble_eq_true e)
theorem hi_sub (h : a ≤ A) : a-b ≤ A := Nat.le_trans (Nat.sub_le _ _) h
theorem hi_sub' (h : a ≤ A) (g : B ≤ b) (e : Nat.ble (A-B) C = true) : a-b ≤ C :=
  Nat.le_trans (Nat.sub_le_sub_right h b)
    (Nat.le_trans (Nat.sub_le_sub_left g A) (Nat.le_of_ble_eq_true e))
theorem hi_div (h : a ≤ A) (g : B ≤ b) (pos : Nat.blt 0 B = true) (e : Nat.ble (A/B) C = true) :
    a/b ≤ C :=
  Nat.le_trans (Nat.div_le_div h g (Nat.ne_of_gt (Nat.blt_eq.mp pos))) (Nat.le_of_ble_eq_true e)
theorem hi_div' (h : a ≤ A) : a/b ≤ A := Nat.le_trans (Nat.div_le_self _ _) h
theorem hi_mod (h : a ≤ A) : a%b ≤ A := Nat.le_trans (Nat.mod_le _ _) h
theorem hi_mod' (g : b ≤ B) (pos : 0 < b) : a%b ≤ B-1 := by have := Nat.mod_lt a pos; omega
theorem hi_pow (n : Nat) (h : a ≤ A) (e : Nat.ble (A^n) C = true) : a^n ≤ C :=
  Nat.le_trans (Nat.pow_le_pow_left h n) (Nat.le_of_ble_eq_true e)
theorem hi_flag (p : Prop) [Decidable p] : flag p ≤ 1 := by unfold flag; split <;> decide
theorem hi_and_left (h : a ≤ A) : a &&& b ≤ A := Nat.le_trans Nat.and_le_left h
theorem hi_and_right (h : b ≤ B) : a &&& b ≤ B := Nat.le_trans Nat.and_le_right h
theorem hi_or (n : Nat) (h : a ≤ A) (g : b ≤ B) (e : Nat.blt A (2^n) = true) (f : Nat.blt B (2^n) = true) :
    a ||| b ≤ 2^n-1 :=
  Nat.le_sub_one_of_lt (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt h (Nat.blt_eq.mp e))
    (Nat.lt_of_le_of_lt g (Nat.blt_eq.mp f)))
theorem hi_xor (n : Nat) (h : a ≤ A) (g : b ≤ B) (e : Nat.blt A (2^n) = true) (f : Nat.blt B (2^n) = true) :
    a ^^^ b ≤ 2^n-1 :=
  Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt h (Nat.blt_eq.mp e))
    (Nat.lt_of_le_of_lt g (Nat.blt_eq.mp f)))
theorem hi_ite (p : Prop) [Decidable p] (h : a ≤ C) (g : b ≤ C) : (if p then a else b) ≤ C := by
  split <;> assumption
theorem hi_cases (p : Prop) [Decidable p] (h : p → a ≤ C) (g : ¬p → b ≤ C) : (if p then a else b) ≤ C := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem hi_min_left (h : a ≤ A) : min a b ≤ A := Nat.le_trans (Nat.min_le_left _ _) h
theorem hi_min_right (h : b ≤ B) : min a b ≤ B := Nat.le_trans (Nat.min_le_right _ _) h
theorem hi_max (h : a ≤ C) (g : b ≤ C) : max a b ≤ C := Nat.max_le.mpr ⟨h,g⟩
theorem hi_weaken (h : a ≤ A) (e : Nat.ble A C = true) : a ≤ C :=
  Nat.le_trans h (Nat.le_of_ble_eq_true e)

theorem lo_zero : 0 ≤ a := Nat.zero_le _
theorem lo_lit (h : Nat.ble A a = true) : A ≤ a := Nat.le_of_ble_eq_true h
theorem lo_add (h : A ≤ a) (g : B ≤ b) (e : Nat.ble C (A+B) = true) : C ≤ a+b :=
  Nat.le_trans (Nat.le_of_ble_eq_true e) (Nat.add_le_add h g)
theorem lo_mul (h : A ≤ a) (g : B ≤ b) (e : Nat.ble C (A*B) = true) : C ≤ a*b :=
  Nat.le_trans (Nat.le_of_ble_eq_true e) (Nat.mul_le_mul h g)
theorem lo_sub (h : A ≤ a) (g : b ≤ B) (e : Nat.ble C (A-B) = true) : C ≤ a-b :=
  Nat.le_trans (Nat.le_of_ble_eq_true e)
    (Nat.le_trans (Nat.sub_le_sub_right h B) (Nat.sub_le_sub_left g a))
theorem lo_gap (h : b+c ≤ a) (g : C ≤ c) : C ≤ a-b := by omega
theorem lo_whole {a b : Nat} (le : b ≤ a) (pos : 1 ≤ b) : 1 ≤ a/b := Nat.div_pos le pos
theorem beside_left {b u v K V : Nat} (h : b+K ≤ u) (g : V ≤ v) : b+(K+V) ≤ u+v := by omega
theorem beside_right {b u v K U : Nat} (h : b+K ≤ v) (g : U ≤ u) : b+(K+U) ≤ u+v := by omega
theorem lo_up {b n c K : Nat} (h : b+K ≤ n) (e : Nat.ble c K = true) (pos : 1 ≤ b) : 1 ≤ (n-c)/b :=
  Nat.div_pos (by have := Nat.le_of_ble_eq_true e; omega) pos
theorem lo_div (h : A ≤ a) (g : b ≤ B) (pos : 0 < b) (e : Nat.ble C (A/B) = true) : C ≤ a/b :=
  Nat.le_trans (Nat.le_of_ble_eq_true e) (Nat.div_le_div h g (Nat.ne_of_gt pos))
theorem lo_pow (n : Nat) (h : A ≤ a) (e : Nat.ble C (A^n) = true) : C ≤ a^n :=
  Nat.le_trans (Nat.le_of_ble_eq_true e) (Nat.pow_le_pow_left h n)
theorem lo_max_left (h : A ≤ a) : A ≤ max a b := Nat.le_trans h (Nat.le_max_left _ _)
theorem lo_max_right (h : B ≤ b) : B ≤ max a b := Nat.le_trans h (Nat.le_max_right _ _)
theorem lo_ite (p : Prop) [Decidable p] (h : C ≤ a) (g : C ≤ b) : C ≤ (if p then a else b) := by
  split <;> assumption
theorem lo_cases (p : Prop) [Decidable p] (h : p → C ≤ a) (g : ¬p → C ≤ b) : C ≤ (if p then a else b) := by
  split
  · exact h ‹_›
  · exact g ‹_›
/-- What goes from `a` towards `b` by at most the way does not go beyond `b`. -/
theorem lo_back (h : x ≤ a-b) (p : C ≤ a) (q : C ≤ b) : C ≤ a-x := by omega
theorem lo_weaken (h : A ≤ a) (e : Nat.ble C A = true) : C ≤ a :=
  Nat.le_trans (Nat.le_of_ble_eq_true e) h

theorem lt_of_hi (h : a ≤ A) (e : Nat.blt A m = true) : a < m :=
  Nat.lt_of_le_of_lt h (Nat.blt_eq.mp e)
theorem hi_share (n M : Nat) (h : a+1 ≤ M*b) (e : Nat.beq M (n+1) = true) : a/b ≤ n := by
  have e := Nat.eq_of_beq_eq_true e
  subst e
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))
theorem hi_share' (n M : Nat) (h : a+1 ≤ b*M) (e : Nat.beq M (n+1) = true) : a/b ≤ n :=
  hi_share a b n M (by rw [Nat.mul_comm]; exact h) e
/-- The high word below the divisor. -/
theorem hi_double (n M : Nat) (h : a/M+1 ≤ b) (e : Nat.beq M (n+1) = true) : a/b ≤ n := by
  refine hi_share' a b n M ?_ e
  have e := Nat.eq_of_beq_eq_true e
  subst e
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mp h
theorem lit_lt (e : Nat.blt a b = true) : a < b := Nat.blt_eq.mp e
theorem le_of_ends (h : a ≤ A) (g : B ≤ b) (e : Nat.ble A B = true) : a ≤ b :=
  Nat.le_trans h (Nat.le_trans (Nat.le_of_ble_eq_true e) g)
theorem pos_of_lo (h : A ≤ a) (e : Nat.blt 0 A = true) : 0 < a :=
  Nat.lt_of_lt_of_le (Nat.blt_eq.mp e) h

/-! ### Relations between products and quotients -/

theorem mul_div_le_right (h : a ≤ c) : a*b/c ≤ b := by
  rcases Nat.eq_zero_or_pos c with z | pos
  · subst z; rw [Nat.div_zero]; exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right b h)
theorem mul_div_le_left (h : b ≤ c) : a*b/c ≤ a := by
  rw [Nat.mul_comm]; exact mul_div_le_right b a c h
/-! A dividend of several terms, each at most some times the divisor: a share that rounds up is
`(x*y+(z-1))/z` or `(x*y-1)/z+1`, and with `y ≤ z` it is no more than `x`. -/

theorem multiple_one {a z : Nat} (h : a ≤ z) : a ≤ 1*z := by rwa [Nat.one_mul]
theorem multiple_lit {n k z C : Nat} (h : k ≤ z) (e : Nat.ble n (C*k) = true) : n ≤ C*z :=
  Nat.le_trans (Nat.le_of_ble_eq_true e) (Nat.mul_le_mul_left C h)
theorem multiple_add {a b z A B C : Nat} (h : a ≤ A*z) (g : b ≤ B*z) (e : Nat.ble (A+B) C = true) : a+b ≤ C*z :=
  Nat.le_trans (Nat.add_le_add h g) (Nat.add_mul A B z ▸ Nat.mul_le_mul_right z (Nat.le_of_ble_eq_true e))
theorem multiple_sub {a b z A : Nat} (h : a ≤ A*z) : a-b ≤ A*z := Nat.le_trans (Nat.sub_le _ _) h
theorem multiple_right {a b z A B C : Nat} (h : a ≤ A) (g : b ≤ B*z) (e : Nat.ble (A*B) C = true) : a*b ≤ C*z :=
  Nat.le_trans (Nat.mul_le_mul h g) (Nat.mul_assoc A B z ▸ Nat.mul_le_mul_right z (Nat.le_of_ble_eq_true e))
theorem multiple_left {a b z A B C : Nat} (h : a ≤ A*z) (g : b ≤ B) (e : Nat.ble (A*B) C = true) : a*b ≤ C*z := by
  rw [Nat.mul_comm a]; exact multiple_right g h (Nat.mul_comm A B ▸ e)
theorem share_times {a z A : Nat} (h : a ≤ A*z) : a/z ≤ A := Nat.div_le_of_le_mul (Nat.mul_comm A z ▸ h)
theorem share_less {a c z A C : Nat} (h : a ≤ A*z) (pos : 1 ≤ c) (e : Nat.beq A (C+1) = true) : (a-c)/z ≤ C := by
  have e := Nat.eq_of_beq_eq_true e
  subst e
  rcases Nat.eq_zero_or_pos z with k | k
  · subst k; rw [Nat.div_zero]; exact Nat.zero_le _
  · refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    have : 0 < (C+1)*z := Nat.mul_pos (Nat.succ_pos C) k
    rw [Nat.mul_comm z]
    generalize (C+1)*z = m at *
    omega

/-- Roots compare like the powers. -/
theorem root_lt {X : Nat} (k : Nat) (h : a^k ≤ X) (g : X < b^k) : a < b :=
  Nat.lt_of_not_le fun le => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le g (Nat.le_trans (Nat.pow_le_pow_left le k) h))
/-- `x*(x*..)` with `k` further factors. Polynomials in normal form have powers of this shape. -/
def chain (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => x * chain x k
theorem chain_power (x : Nat) : ∀ k, chain x k = x^(k+1)
  | 0 => (Nat.pow_one x).symm
  | k+1 => by rw [chain,chain_power x k,Nat.pow_succ x (k+1),Nat.mul_comm]
theorem root_lt_chain {a b X : Nat} (k : Nat) (h : chain a k ≤ X) (g : X < chain b k) : a < b :=
  root_lt a b (k+1) (chain_power a k ▸ h) (chain_power b k ▸ g)
theorem common_factor {g x y : Nat} (ea : a = g*x) (eb : b = g*y) (h : x ≤ y) : a ≤ b := by
  rw [ea,eb]; exact Nat.mul_le_mul_left g h
/-- What is left after a rounded share is at least the exact rest. -/
theorem rest_of_share {x n t u : Nat} (e : n = x*u) : x*(t-u) ≤ (x-n/t)*t := by
  rw [Nat.sub_mul,Nat.mul_sub,e]
  exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _
theorem rests_of_shares {x y n m t u v L : Nat} (e : n = x*u) (f : m = y*v) (pos : 0 < t)
    (h : L*(t*t) ≤ (x*(t-u))*(y*(t-v))) : L ≤ (x-n/t)*(y-m/t) := by
  refine Nat.le_of_mul_le_mul_right (Nat.le_trans h ?_) (Nat.mul_pos pos pos)
  have := Nat.mul_le_mul (rest_of_share (t := t) e) (rest_of_share (t := t) f)
  rwa [Nat.mul_mul_mul_comm (x-n/t) t (y-m/t) t] at this
theorem mod_parts : a/b*b + a%b = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a b
theorem mod_below (pos : 0 < b) : a%b < b := Nat.mod_lt a pos
theorem div_floor : a/b*b ≤ a := Nat.div_mul_le_self a b
theorem div_above (pos : 0 < b) : a < a/b*b+b := by
  have := Nat.lt_mul_div_succ a pos
  rwa [Nat.mul_succ,Nat.mul_comm b] at this
theorem mul_mono (h : a ≤ b) : a*c ≤ b*c := Nat.mul_le_mul_right c h
theorem mul_mono' (h : a ≤ b) : c*a ≤ c*b := Nat.mul_le_mul_left c h
theorem sub_both {a b c d : Nat} (h : a ≤ b) (k : d ≤ c) : a-c ≤ b-d := by omega
theorem mul_both (h : a ≤ b) (g : c ≤ d) : a*c ≤ b*d := Nat.mul_le_mul h g
/-- The same with the factors of one product in the other order. -/
theorem mul_cross (h : a ≤ b) (g : c ≤ d) : a*c ≤ d*b := Nat.mul_comm d b ▸ Nat.mul_le_mul h g
theorem rest_same {x m b : Nat} (h : x = b) : x%m ≤ b := h ▸ Nat.mod_le x m
theorem mul_pos' (h : 0 < a) (g : 0 < b) : 0 < a*b := Nat.mul_pos h g

theorem hi_power {a A n N C : Nat} (h : a ≤ A) (g : n ≤ N) (pos : Nat.blt 0 A = true)
    (e : Nat.ble (A^N) C = true) : a^n ≤ C :=
  Nat.le_trans (Nat.pow_le_pow_left h n)
    (Nat.le_trans (Nat.pow_le_pow_right (Nat.blt_eq.mp pos) g) (Nat.le_of_ble_eq_true e))
theorem lo_power {a n : Nat} (h : 1 ≤ a) : 1 ≤ a^n := Nat.pow_pos h

end Hence.Core.Tactic
