import Hence.Core.Tactic.Attr
import Hence.Core.Tactic.Word

/-! Rewriting rules for conditions, overflow tests, masks and double words. -/
namespace Hence.Core.Tactic
open EVM

attribute [word_simp] EVM.modulus Nat.shiftLeft_eq Nat.lt_add_one_iff Nat.add_one_le_iff Nat.div_div_eq_div_mul flag_eq_zero flag_eq_one zero_eq_flag flag_or flag_and flag_xor flag_eq_flag
  ite_flag_zero Nat.shiftRight_eq_div_pow Nat.not_lt Nat.not_le ne_eq Decidable.not_not gt_iff_lt ge_iff_le
  Nat.add_zero Nat.zero_add Nat.mul_one Nat.one_mul Nat.mul_zero Nat.zero_mul Nat.sub_zero
  Nat.div_one Nat.zero_div Nat.zero_mod Nat.sub_self Nat.pow_zero Nat.pow_one
  Nat.zero_le Nat.le_refl Nat.lt_irrefl Nat.le_zero_eq Nat.not_lt_zero
  and_true true_and and_false false_and or_true true_or or_false false_or not_true_eq_false
  not_false_eq_true ite_true ite_false iff_true true_iff iff_false false_iff eq_self
  and_self or_self iff_self ite_self forall_const true_implies implies_true false_implies
  Nat.zero_or Nat.or_zero Nat.zero_and Nat.and_zero
  Nat.min_self Nat.max_self dite_true dite_false dite_eq_ite

@[word_simp] theorem flag_ne (p : Prop) [Decidable p] : (1 = flag p) = p := by
  rw [show (1 = flag p) = (flag p = 1) from propext eq_comm,flag_eq_one]
@[word_simp] theorem flag_pos (p : Prop) [Decidable p] : (0 < flag p) = p := by
  unfold flag; split <;> simp_all
@[word_simp] theorem flag_lt_one (p : Prop) [Decidable p] : (flag p < 1) = ¬p := by
  unfold flag; split <;> simp_all
@[word_simp] theorem flag_mul (p q : Prop) [Decidable p] [Decidable q] : flag p * flag q = flag (p ∧ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
@[word_simp] theorem flag_T [d : Decidable True] : flag True = 1 := ite_eq_left trivial
@[word_simp] theorem flag_F [d : Decidable False] : flag False = 0 := ite_eq_right not_false
@[word_simp] theorem ite_one_zero (p : Prop) [Decidable p] : (if p then 1 else 0) = flag p := rfl
@[word_simp] theorem not_and' (p q : Prop) : (¬(p ∧ q)) = (¬p ∨ ¬q) :=
  propext Classical.not_and_iff_not_or_not
@[word_simp] theorem not_or' (p q : Prop) : (¬(p ∨ q)) = (¬p ∧ ¬q) := propext not_or
@[word_simp] theorem not_imp' (p q : Prop) : (¬(p → q)) = (p ∧ ¬q) := propext Classical.not_imp

/-! ### Overflow tests as written by compilers -/

theorem test_add {m a b : Nat} (ha : a < m) (hb : b < m) : ((a+b)%m < a) = (m ≤ a+b) := by
  apply propext
  by_cases h : a+b < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
theorem test_add' {m a b : Nat} (ha : a < m) (hb : b < m) : ((a+b)%m < b) = (m ≤ a+b) := by
  rw [Nat.add_comm]; exact test_add hb ha
theorem test_add_le {m a b : Nat} (ha : a < m) (hb : b < m) : (a ≤ (a+b)%m) = (a+b < m) := by
  have := test_add ha hb
  apply propext
  rw [← Nat.not_lt,this,Nat.not_le]
theorem test_add_le' {m a b : Nat} (ha : a < m) (hb : b < m) : (b ≤ (a+b)%m) = (a+b < m) := by
  rw [Nat.add_comm]; exact test_add_le hb ha
theorem test_sub {m a b : Nat} (ha : a < m) (hb : b < m) : (a < (a+m-b)%m) = (a < b) := by
  apply propext
  by_cases h : b ≤ a
  · rw [word_sub m a b h ha]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem test_mul {m a b : Nat} (ha : a < m) : (a*b%m/b = a) = ((b = 0 → a = 0) ∧ a*b < m) := by
  apply propext
  rcases Nat.eq_zero_or_pos b with z | pos
  · subst z
    simp only [Nat.mul_zero,Nat.zero_mod,Nat.div_zero,true_implies]
    omega
  · constructor
    · intro h
      refine ⟨by omega,?_⟩
      apply Nat.lt_of_not_le
      intro over
      have small := Nat.mod_lt (a*b) (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)
      have : a*b ≤ a*b%m := by
        have := Nat.div_mul_le_self (a*b%m) b
        rwa [h] at this
      omega
    · rintro ⟨-,h⟩
      rw [Nat.mod_eq_of_lt h,Nat.mul_div_cancel _ pos]
theorem test_mul' {m a b : Nat} (hb : b < m) : (a*b%m/a = b) = ((a = 0 → b = 0) ∧ a*b < m) := by
  rw [Nat.mul_comm]; exact test_mul hb
@[word_simp] theorem test_mul_zero {m a b : Nat} : (b = 0 ∨ (b = 0 → a = 0) ∧ a*b < m) = (b = 0 ∨ a*b < m) :=
  propext ⟨fun h => h.elim .inl (fun g => .inr g.2),fun h => by
    by_cases z : b = 0
    · exact .inl z
    · exact .inr ⟨fun e => absurd e z,h.resolve_left z⟩⟩

/-! ### Fields inside a word -/

theorem or_apart {x y : Nat} (n : Nat) (h : x < 2^n) : x ||| y*2^n = x + y*2^n := by
  rw [Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt h,Nat.add_comm]
theorem or_apart' {x y : Nat} (n : Nat) (h : x < 2^n) : y*2^n ||| x = x + y*2^n := by
  rw [Nat.or_comm]; exact or_apart n h

/-- A disjunction with a field whose place `s..t` is empty. -/
theorem or_free {x y : Nat} (s t : Nat) (st : s ≤ t) (hx : x/2^s % 2^(t-s) = 0) (hy : y < 2^t)
    (low : y % 2^s = 0) : x ||| y = x + y := by
  have pow : 2^t = 2^s*2^(t-s) := by rw [← Nat.pow_add,Nat.add_sub_cancel' st]
  have ex : x = x%2^s + x/2^t*2^t := by
    have a := Nat.mod_add_div x (2^s)
    have b := Nat.mod_add_div (x/2^s) (2^(t-s))
    rw [hx,Nat.zero_add,Nat.div_div_eq_div_mul,← pow] at b
    have : 2^s*(x/2^s) = x/2^t*2^t := by
      rw [← b,← Nat.mul_assoc,← pow,Nat.mul_comm]
    omega
  have ey : y = y/2^s*2^s := by have := Nat.div_add_mod y (2^s); rw [low,Nat.mul_comm] at this; omega
  have small : x%2^s < 2^s := Nat.mod_lt _ (Nat.two_pow_pos s)
  have small' : x%2^s < 2^t := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) st)
  have both : x%2^s + y < 2^t := by
    have : x%2^s + y = x%2^s ||| y := by rw [ey]; exact (or_apart s small).symm
    rw [this]; exact Nat.or_lt_two_pow small' hy
  calc x ||| y = (x%2^s ||| x/2^t*2^t) ||| y := by rw [or_apart t small',← ex]
    _ = (x%2^s ||| y) ||| x/2^t*2^t := by
      rw [Nat.or_assoc,Nat.or_comm (x/2^t*2^t),← Nat.or_assoc]
    _ = (x%2^s + y) + x/2^t*2^t := by
      have : x%2^s ||| y = x%2^s + y := by
        have := or_apart (x := x%2^s) (y := y/2^s) s small
        rwa [← ey] at this
      rw [this,or_apart t both]
    _ = x + y := by omega

theorem or_field {x y : Nat} (s t : Nat) (st : Nat.ble s t = true) (hx : x/2^s % 2^(t-s) = 0)
    (hy : y*2^s < 2^t) : x ||| y*2^s = x + y*2^s :=
  or_free s t (Nat.le_of_ble_eq_true st) hx hy (Nat.mul_mod_left y (2^s))
theorem or_field' {x y : Nat} (s t : Nat) (st : Nat.ble s t = true) (hx : x/2^s % 2^(t-s) = 0)
    (hy : y*2^s < 2^t) : y*2^s ||| x = x + y*2^s := by
  rw [Nat.or_comm]; exact or_field s t st hx hy

/-- Clearing the field of `b` bits at offset `s` of a word of `w` bits. -/
theorem and_hole {x : Nat} (w s b : Nat) (h : x < 2^w) (fit : s+b ≤ w) :
    x &&& (2^w-1 - (2^b-1)*2^s) = x%2^s + x/2^(s+b)*2^(s+b) := by
  have low : x%2^s < 2^(s+b) := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos s))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right s b))
  rw [← or_apart (s+b) low]
  have shape : 2^w-1 - (2^b-1)*2^s = (2^w-1) ^^^ ((2^b-1)*2^s) := by
    apply Nat.eq_of_testBit_eq
    intro i
    have e : (2^w-1) - (2^b-1)*2^s = 2^w - ((2^b-1)*2^s + 1) := by omega
    have lt : (2^b-1)*2^s < 2^w := by
      have : 2^(s+b) ≤ 2^w := Nat.pow_le_pow_right (by decide) fit
      rw [Nat.pow_add,Nat.mul_comm] at this
      have p := Nat.two_pow_pos s
      rw [Nat.sub_mul]; have := Nat.two_pow_pos b
      have : 1*2^s ≤ 2^b*2^s := Nat.mul_le_mul_right _ this
      omega
    rw [e,Nat.testBit_two_pow_sub_succ lt,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    by_cases hi : i < w
    · simp [hi]
    · have : ((2^b-1)*2^s).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi,this]
  rw [shape]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow,Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow]
  by_cases hw : i < w
  · by_cases a : i < s
    · have : ¬s ≤ i := by omega
      have : ¬s+b ≤ i := by omega
      simp [*]
    · by_cases c : i < s+b
      · have : s ≤ i := by omega
        have : i-s < b := by omega
        have : ¬s+b ≤ i := by omega
        simp [*]
      · have : s ≤ i := by omega
        have : ¬i-s < b := by omega
        have : s+b ≤ i := by omega
        have : i-(s+b)+(s+b) = i := by omega
        simp [*]
  · have : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    have r : s+b ≤ i := by omega
    have : i-(s+b)+(s+b) = i := by omega
    simp [*]

/-! ### Facts for the table of bounds -/

theorem pred_hi {a n m : Nat} (h : a < n) (e : Nat.ble n (m+1) = true) : a ≤ m :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true e))
theorem lt_one {a b : Nat} (h : a < b) : 1 ≤ b := Nat.lt_of_le_of_lt (Nat.zero_le a) h
theorem ne_one {a : Nat} (h : ¬a = 0) : 1 ≤ a := Nat.pos_of_ne_zero h
theorem ne_one' {a : Nat} (h : ¬0 = a) : 1 ≤ a := Nat.pos_of_ne_zero (fun e => h e.symm)
theorem part_left {a b c : Nat} (h : a+b ≤ c) : a ≤ c := Nat.le_trans (Nat.le_add_right a b) h
theorem part_right {a b c : Nat} (h : a+b ≤ c) : b ≤ c := Nat.le_trans (Nat.le_add_left b a) h
theorem factor_left {a b c k n m : Nat} (h : a*b ≤ c) (lo : k ≤ b) (hi : c ≤ n)
    (pos : Nat.blt 0 k = true) (e : Nat.ble (n/k) m = true) : a ≤ m :=
  Nat.le_trans ((Nat.le_div_iff_mul_le (Nat.blt_eq.mp pos)).mpr
    (Nat.le_trans (Nat.mul_le_mul_left a lo) (Nat.le_trans h hi))) (Nat.le_of_ble_eq_true e)
theorem factor_right {a b c k n m : Nat} (h : a*b ≤ c) (lo : k ≤ a) (hi : c ≤ n)
    (pos : Nat.blt 0 k = true) (e : Nat.ble (n/k) m = true) : b ≤ m :=
  factor_left (Nat.mul_comm a b ▸ h) lo hi pos e
theorem factor_left' {a b c : Nat} (h : a*b ≤ c) (lo : 1 ≤ b) : a ≤ c :=
  Nat.le_trans (Nat.le_mul_of_pos_right a lo) h
theorem factor_right' {a b c : Nat} (h : a*b ≤ c) (lo : 1 ≤ a) : b ≤ c :=
  Nat.le_trans (Nat.le_mul_of_pos_left b lo) h
theorem product_left {a b c : Nat} (h : c ≤ a*b) (pos : 1 ≤ c) : 1 ≤ a := by
  rcases Nat.eq_zero_or_pos a with z | p
  · subst z; omega
  · exact p
theorem product_right {a b c : Nat} (h : c ≤ a*b) (pos : 1 ≤ c) : 1 ≤ b :=
  product_left (Nat.mul_comm a b ▸ h) pos
theorem minuend {a b c : Nat} (h : c ≤ a-b) : c ≤ a := Nat.le_trans h (Nat.sub_le a b)
theorem subtrahend {a b c : Nat} (h : c ≤ a-b) (pos : 1 ≤ c) : b ≤ a := by omega
theorem dividend {a b c : Nat} (h : c ≤ a/b) : c ≤ a := Nat.le_trans h (Nat.div_le_self a b)
theorem divisor {a b c : Nat} (h : c ≤ a/b) (pos : 1 ≤ c) : b ≤ a := by
  apply Nat.le_of_not_lt
  intro lt
  rw [Nat.div_eq_of_lt lt] at h; omega
theorem divisor_pos {a b c : Nat} (h : c ≤ a/b) (pos : 1 ≤ c) : 1 ≤ b := by
  rcases Nat.eq_zero_or_pos b with z | p
  · subst z; rw [Nat.div_zero] at h; omega
  · exact p
theorem quotient_hi {a b c n k m : Nat} (h : a/b ≤ c) (hi : c ≤ n) (hb : b ≤ k) (pos : 1 ≤ b)
    (e : Nat.ble (n*k+(k-1)) m = true) : a ≤ m := by
  refine Nat.le_trans ?_ (Nat.le_of_ble_eq_true e)
  have q : a/b ≤ n := Nat.le_trans h hi
  have := Nat.lt_mul_div_succ a pos
  have : b*(a/b+1) ≤ k*(n+1) := Nat.mul_le_mul hb (Nat.succ_le_succ q)
  have : k*(n+1) = n*k+k := by rw [Nat.mul_succ,Nat.mul_comm]
  omega

theorem max_part {P : Nat → Prop} {x : Nat} (h : Math.IsMax P x) : P x ∧ ∀ y, P y → y ≤ x := h
theorem min_part {P : Nat → Prop} {x : Nat} (h : Math.IsMin P x) : P x ∧ ∀ y, P y → x ≤ y := h

end Hence.Core.Tactic
