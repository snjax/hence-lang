import Hence.Core.Tactic.Attr
import Hence.Core.Tactic.Report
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
  Nat.zero_or Nat.or_zero Nat.or_eq_zero_iff Nat.zero_and Nat.and_zero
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
/-! A condition with several clauses is a nest of choices between 0 and 1. A clause that was
rewritten carries another proof that it can be decided, so the rules accept every such proof. -/
section
variable {p q : Prop} {dp : Decidable p} {dq : Decidable q}
@[word_simp] theorem ite_zero_one : (if p then 0 else 1) = flag (¬p) := by
  unfold flag; by_cases p <;> simp_all
@[word_simp] theorem ite_zero_flag : (if p then 0 else flag q) = flag (¬p ∧ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
@[word_simp] theorem ite_one_flag : (if p then 1 else flag q) = flag (p ∨ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
@[word_simp] theorem ite_flag_one : (if p then flag q else 1) = flag (¬p ∨ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
@[word_simp] theorem ite_flag_zero' : (if p then flag q else 0) = flag (p ∧ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp_all
/-! A choice has one spelling: its condition is no negation, and it compares with `<`. -/
@[word_simp] theorem ite_neg {α : Type} {d : Decidable (¬p)} {x y : α} : (if ¬p then x else y) = if p then y else x := by
  by_cases h : p <;> simp [h]
@[word_simp] theorem ite_le {α : Type} {a b : Nat} {d : Decidable (a ≤ b)} {x y : α} :
    (if a ≤ b then x else y) = if b < a then y else x := by
  by_cases h : a ≤ b
  · rw [ite_eq_left h,ite_eq_right (Nat.not_lt.mpr h)]
  · rw [ite_eq_right h,ite_eq_left (Nat.lt_of_not_le h)]
end
/-- Behind the test of a guess, `¬(high = 0 ∧ low ≠ 0)`, the code tests `high = 0` again: together they say that both
words are zero. This goes first. Taken apart, the two tests become a choice between comparisons, and nobody sees any
more that they were about one number. -/
@[word_simp ↓] theorem not_both_and (p q : Prop) : (¬(p ∧ q) ∧ p) = (p ∧ ¬q) :=
  propext ⟨fun ⟨n,a⟩ => ⟨a,fun b => n ⟨a,b⟩⟩,fun ⟨a,b⟩ => ⟨fun h => b h.2,a⟩⟩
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

/-- The other overflow test of a product compares a factor with a quotient. A divisor that is zero needs no case of its own. -/
@[word_simp] theorem test_quotient {n a b : Nat} : (a = 0 ∨ b ≤ n/a) = (b*a ≤ n) := by
  rcases Nat.eq_zero_or_pos a with z | pos
  · simp [z]
  · rw [Nat.le_div_iff_mul_le pos]; exact propext ⟨fun h => h.resolve_left (by omega),.inr⟩
@[word_simp] theorem test_quotient' {n a b : Nat} : (¬a = 0 ∧ n/a < b) = (n < b*a) := by
  have e := congrArg Not (test_quotient (n := n) (a := a) (b := b))
  rwa [not_or,Nat.not_le,Nat.not_le] at e

/-! ### Limbs. A number `N` is held as `N%m`, `N/m%m`, `N/m/m%m` and so on. -/

@[word_simp] theorem lex_lt {m a b : Nat} (pos : 0 < m) :
    (a/m < b/m ∨ a/m = b/m ∧ a%m < b%m) = (a < b) := by
  have x := Nat.div_add_mod a m
  have y := Nat.div_add_mod b m
  have := Nat.mod_lt a pos
  have := Nat.mod_lt b pos
  generalize a%m = r at *; generalize b%m = s at *
  generalize a/m = p at *; generalize b/m = q at *
  subst x y
  apply propext
  constructor
  · rintro (h | ⟨rfl,h⟩)
    · have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this; omega
    · omega
  · intro h
    rcases Nat.lt_trichotomy p q with l | e | g
    · exact .inl l
    · subst e; exact .inr ⟨rfl,by omega⟩
    · have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt g)
      rw [Nat.mul_succ] at this; omega
theorem lex_eq {m a b : Nat} : (a/m = b/m ∧ a%m = b%m) = (a = b) := by
  apply propext
  constructor
  · rintro ⟨h,g⟩
    rw [← Nat.div_add_mod a m,← Nat.div_add_mod b m,h,g]
  · rintro rfl; exact ⟨rfl,rfl⟩
@[word_simp] theorem lex_step {m a b : Nat} (r : Prop) (pos : 0 < m) :
    (a/m < b/m ∨ a/m = b/m ∧ (a%m < b%m ∨ a%m = b%m ∧ r)) = (a < b ∨ a = b ∧ r) := by
  rw [show (a/m < b/m ∨ a/m = b/m ∧ (a%m < b%m ∨ a%m = b%m ∧ r)) =
    ((a/m < b/m ∨ a/m = b/m ∧ a%m < b%m) ∨ (a/m = b/m ∧ a%m = b%m) ∧ r) by
      apply propext; grind,lex_lt pos,lex_eq]
@[word_simp] theorem lex_le {m a b : Nat} (pos : 0 < m) :
    (a/m < b/m ∨ a/m = b/m ∧ a%m ≤ b%m) = (a ≤ b) := by
  have e : (a%m ≤ b%m) = (a%m < b%m ∨ a%m = b%m ∧ True) := by
    apply propext; rw [and_true]; exact Nat.le_iff_lt_or_eq
  rw [e,lex_step True pos,and_true]
  exact propext Nat.le_iff_lt_or_eq.symm
/-- The negated comparison as it appears after a branch. -/
@[word_simp] theorem lex_not {m a b : Nat} (pos : 0 < m) :
    (b/m ≤ a/m ∧ (a/m = b/m → b%m ≤ a%m)) = (b ≤ a) := by
  have e := lex_lt (a := a) (b := b) pos
  have n : (b ≤ a) = ¬(a/m < b/m ∨ a/m = b/m ∧ a%m < b%m) := by
    rw [e]; exact propext Nat.not_lt.symm
  rw [n]
  exact propext (by rw [not_or,Nat.not_lt,not_and,Nat.not_lt])
@[word_simp] theorem lex_not' {m a b : Nat} (pos : 0 < m) :
    (b/m ≤ a/m ∧ (¬a/m = b/m ∨ b%m ≤ a%m)) = (b ≤ a) := by
  rw [← lex_not (a := a) (b := b) pos,Classical.or_iff_not_imp_left,Classical.not_not]
/-- The two parts of `lex_not'` as separate facts. -/
theorem lex_join {m a b : Nat} (pos : 0 < m) (h : a/m ≤ b/m) (g : ¬a/m = b/m ∨ a%m ≤ b%m) : a ≤ b :=
  lex_not' pos ▸ ⟨h,g.imp_left fun n e => n e.symm⟩
theorem lex_join' {m a b : Nat} (pos : 0 < m) (h : a/m ≤ b/m) (g : ¬b/m = a/m ∨ a%m ≤ b%m) : a ≤ b :=
  lex_not' pos ▸ ⟨h,g⟩
/-- The equation may be written from either side: its order is that of the terms, not of the limbs. -/
@[word_simp] theorem lex_lt_symm {m a b : Nat} (pos : 0 < m) :
    (a/m < b/m ∨ b/m = a/m ∧ a%m < b%m) = (a < b) := by rw [eq_comm (a := b/m),lex_lt pos]
@[word_simp] theorem lex_le_symm {m a b : Nat} (pos : 0 < m) :
    (a/m < b/m ∨ b/m = a/m ∧ a%m ≤ b%m) = (a ≤ b) := by rw [eq_comm (a := b/m),lex_le pos]
@[word_simp] theorem lex_not_symm {m a b : Nat} (pos : 0 < m) :
    (b/m ≤ a/m ∧ (b/m = a/m → b%m ≤ a%m)) = (b ≤ a) := by rw [eq_comm (a := b/m),lex_not pos]
@[word_simp] theorem lex_not_symm' {m a b : Nat} (pos : 0 < m) :
    (b/m ≤ a/m ∧ (¬b/m = a/m ∨ b%m ≤ a%m)) = (b ≤ a) := by rw [eq_comm (a := b/m),lex_not' pos]

/-- A carry out of a sum of two words. -/
theorem carry_bit {m x : Nat} (pos : 0 < m) (h : x < 2*m) : flag (m ≤ x) = x/m := by
  unfold flag
  split
  · have : (x-m)/m = 0 := Nat.div_eq_of_lt (by omega)
    have e : x = x-m+m := by omega
    rw [e,Nat.add_div_right _ pos,this]
  · rw [Nat.div_eq_of_lt (by omega)]
/-- The same test against the greatest word. -/
theorem carry_bit' {m x k : Nat} (e : Nat.beq (k+1) m = true) (h : x < 2*m) : flag (k < x) = x/m := by
  have e := Nat.eq_of_beq_eq_true e
  subst e
  exact carry_bit (Nat.succ_pos k) h
theorem carry_left {m a b : Nat} (ha : a < m) (hb : b < m) : flag ((a+b)%m < a) = (a+b)/m := by
  rw [← carry_bit (by omega) (by omega)]
  unfold flag; simp only [test_add ha hb]
theorem carry_right {m a b : Nat} (ha : a < m) (hb : b < m) : flag ((a+b)%m < b) = (a+b)/m := by
  rw [← carry_bit (by omega) (by omega)]
  unfold flag; simp only [test_add' ha hb]
/-- The same carry when the sum is already a polynomial `S = A+B`. -/
theorem carry_low {m S A B : Nat} (pos : 0 < m) (h : S = A+B) : flag (S%m < B%m) = (A%m + B%m)/m := by
  have := carry_right (Nat.mod_lt A pos) (Nat.mod_lt B pos)
  rwa [← Nat.add_mod,← h] at this
theorem carry_word {m S A B : Nat} (hb : B < m) (h : S = A+B) : flag (S%m < B) = (A%m + B)/m := by
  have := carry_low (Nat.zero_lt_of_lt hb) h
  rwa [Nat.mod_eq_of_lt hb] at this
/-- The carry of a sum `W` goes to the upper part of its other addend. -/
theorem carry_joined {m W X Y : Nat} (hb : Y < m) (h : W = X+Y) : flag (W%m < Y) + X/m = W/m := by
  have pos := Nat.zero_lt_of_lt hb
  rw [carry_word hb h,h]
  have e : X+Y = X%m + Y + m*(X/m) := by have := Nat.mod_add_div X m; omega
  rw [e,Nat.add_mul_div_left _ _ pos]
/-- The high part of a number `R` in limbs times `c`, by the parts of `R`. -/
theorem product_high {m N B c R : Nat} (pos : 0 < m) (hN : N = c*R) (hB : B = c*(R/m)) :
    N/m = c*(R%m)/m + B := by
  subst hN hB
  have e : c*R = c*(R%m) + m*(c*(R/m)) := by
    rw [Nat.mul_left_comm m,← Nat.mul_add,Nat.mod_add_div]
  rw [e,Nat.add_mul_div_left _ _ pos]
/-- The high part of a sum `A+R` in limbs, by the parts of `R`. -/
theorem sum_high {m N R A : Nat} (pos : 0 < m) (h : N = A+R) : N/m = (A + R%m)/m + R/m := by
  subst h
  have e : A+R = A + R%m + m*(R/m) := by rw [Nat.add_assoc,Nat.mod_add_div]
  rw [e,Nat.add_mul_div_left _ _ pos]
/-- The multiples of `m` in a sum are its quotient if the rest is less than `m`. -/
theorem multiples_div {m N R o : Nat} (small : R < m) (h : N = R + m*o) : N/m = o := by
  subst h; rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt small),Nat.div_eq_of_lt small,Nat.zero_add]
/-- A borrow. -/
theorem borrow_bit {m p q : Nat} (hp : p < m) (hq : q < m) : flag (p < q) = (q+(m-1)-p)/m := by
  rw [← carry_bit (by omega) (by omega)]
  unfold flag
  have : (p < q) = (m ≤ q+(m-1)-p) := propext (by omega)
  simp only [this]
theorem bit_or {x y : Nat} (h : x+y ≤ 1) : x ||| y = x+y := by
  have : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem quotient_twice {w k m n : Nat} (h : Nat.beq (k*m) n = true) : w/n = w/k/m := by
  rw [← Nat.eq_of_beq_eq_true h,Nat.div_div_eq_div_mul]

/-- A quotient takes back the high parts `r` of the numbers whose low parts are in its dividend. -/
theorem join {m T r A : Nat} (F : Nat → Nat) (pos : 0 < m) (h : T + m*r = F (A%m + m*(A/m))) :
    T/m + r = F A/m := by
  rw [Nat.mod_add_div] at h
  rw [← h,Nat.add_mul_div_left _ _ pos]

/-- The partial products of two numbers that both have an upper part. What is counted twice is a multiple of `m`. -/
theorem join_both {m A B c t T r : Nat} (pos : 0 < m) (h : T = c*(A%m*(B%m)) + t) (k : r = c*(B*(A/m) + A*(B/m))) :
    T/m + r = (c*(A*B) + t)/m + c*(m*(A/m*(B/m))) := by
  have e : T + m*r = c*(A*B) + t + m*(c*(m*(A/m*(B/m)))) := by
    have a := Nat.mod_add_div A m
    have b := Nat.mod_add_div B m
    subst h k
    generalize A%m = p at *; generalize B%m = q at *
    generalize A/m = P at *; generalize B/m = Q at *
    subst a b; grind
  rw [← Nat.add_mul_div_left _ _ pos,e,Nat.add_mul_div_left _ _ pos]

/-- The carry into the third word: `B` is what the upper parts give, and the rest is less than two
words. -/
theorem carry_next {m K X B R : Nat} (pos : 0 < m) (k : Nat.beq (m*m) K = true) (e : X = m*B+R) (small : R < K) :
    flag (X/m%m < B%m) + B/m = X/K := by
  have k := Nat.eq_of_beq_eq_true k
  subst e k
  have q : (m*B+R)/m = B+R/m := by rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.add_comm]
  have less : R/m < m := Nat.div_lt_of_lt_mul small
  rw [← Nat.div_div_eq_div_mul,q]
  have b := Nat.mod_add_div B m
  have low := Nat.mod_lt B pos
  generalize R/m = r at *
  have whole : B+r = (B%m+r)+m*(B/m) := by omega
  rw [whole,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos]
  unfold flag
  by_cases c : B%m+r < m
  · rw [Nat.mod_eq_of_lt c,Nat.div_eq_of_lt c,ite_eq_right (by omega)]
  · have one : (B%m+r)/m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have rest : (B%m+r)%m = B%m+r-m := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [one,rest,ite_eq_left (by omega)]
theorem carry_last {m K X B R : Nat} (pos : 0 < m) (k : Nat.beq (m*m) K = true) (e : X = m*B+R) (small : R < K) (b : B < m) :
    flag (X/m%m < B) = X/K := by
  have := carry_next pos k e small
  rwa [Nat.mod_eq_of_lt b,Nat.div_eq_of_lt b,Nat.add_zero] at this
/-- The middle words of a sum of two numbers give one carry at most: either their own sum `A` leaves the
word, or the carry `R/m` of the lowest words is what does it. -/
theorem carry_once {m X B R A : Nat} (pos : 0 < m) (e : X = m*B+R) (small : R < 2*m) (two : A+2 ≤ 2*m)
    (same : A%m = B%m) : flag (X/m%m < B%m) + A/m ≤ 1 := by
  subst e
  have q : (m*B+R)/m = B+R/m := by rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.add_comm]
  have less : R/m < 2 := Nat.div_lt_of_lt_mul (by omega)
  have top : A/m < 2 := Nat.div_lt_of_lt_mul (by omega)
  have a := Nat.div_add_mod A m
  have low := Nat.mod_lt B pos
  rw [q,← Nat.mod_add_mod]
  rw [same] at a
  generalize R/m = r at *; generalize A/m = c at *; generalize B%m = b at *
  unfold flag
  by_cases h : b+r < m
  · rw [Nat.mod_eq_of_lt h,ite_eq_right (by omega)]; omega
  · have : c = 0 := by
      rcases (by omega : c = 0 ∨ c = 1) with z | z
      · exact z
      · subst z; omega
    subst this
    split <;> omega
theorem carry_once' {m X B R A : Nat} (pos : 0 < m) (e : X = m*B+R) (small : R < 2*m) (two : A+2 ≤ 2*m)
    (same : A%m = B%m) : A/m + flag (X/m%m < B%m) ≤ 1 := by
  rw [Nat.add_comm]; exact carry_once pos e small two same
theorem no_carry {m X B R : Nat} (pos : 0 < m) (e : X = m*B+R) : (X/m < B) = False := by
  refine eq_false (Nat.not_lt_of_le ?_)
  rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm,e]
  exact Nat.le_add_right _ _

/-- A number times a cofactor by its parts. -/
theorem parts (a m c : Nat) : a*c = m*(a/m*c) + a%m*c := by
  rw [← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod]

/-- The high part of a difference of two numbers in limbs. -/
theorem high_difference {m a b : Nat} (pos : 0 < m) (le : b ≤ a) :
    a/m - b/m - flag (a%m < b%m) = (a-b)/m := by
  have x := Nat.div_add_mod a m
  have y := Nat.div_add_mod b m
  have := Nat.mod_lt a pos
  have := Nat.mod_lt b pos
  generalize a%m = r at *; generalize b%m = s at *
  have qp : b/m ≤ a/m := Nat.div_le_div_right le
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le qp
  rw [e] at x ⊢
  generalize b/m = q at *
  rw [Nat.mul_add] at x
  rw [Nat.add_sub_cancel_left]
  unfold flag
  split
  · have : u ≠ 0 := by rintro rfl; omega
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero this
    rw [Nat.mul_succ] at x
    rw [show a-b = m+r-s + m*v by omega,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]
    omega
  · rw [show a-b = r-s + m*u by omega,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]
    omega

theorem high_sub_word {m a b : Nat} (le : b ≤ a) (h : a/m < m) :
    (a/m - b/m + m - flag (a%m < b%m))%m = (a-b)/m := by
  have pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have e := high_difference pos le
  have small : flag (a%m < b%m) ≤ a/m - b/m := by
    unfold flag
    split
    · next lt =>
      have x := Nat.div_add_mod a m
      have y := Nat.div_add_mod b m
      have qp : b/m ≤ a/m := Nat.div_le_div_right le
      have : b/m ≠ a/m := by intro e; rw [e] at y; omega
      omega
    · exact Nat.zero_le _
  rw [word_sub m _ _ small (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h),e]
theorem high_sub_small {m a b : Nat} (le : b ≤ a) (hb : b < m) (h : a/m < m) :
    (a/m + m - flag (a%m < b))%m = (a-b)/m := by
  have := high_sub_word le h
  rwa [Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt hb,Nat.sub_zero] at this

theorem mod_add {m a b c d : Nat} (h : a%m = c%m) (g : b%m = d%m) : (a+b)%m = (c+d)%m := by
  rw [Nat.add_mod,h,g,← Nat.add_mod]
theorem mod_mul {m a b c d : Nat} (h : a%m = c%m) (g : b%m = d%m) : (a*b)%m = (c*d)%m := by
  rw [Nat.mul_mod,h,g,← Nat.mul_mod]
theorem mod_lit {m k r : Nat} (h : Nat.beq (k%m) (r%m) = true) : k%m = r%m := Nat.eq_of_beq_eq_true h
theorem mod_drop {m a b : Nat} (h : a%m = b%m) : (a%m)%m = b%m := by rw [Nat.mod_mod,h]

/-- A choice between two words without a jump. -/
@[word_simp] theorem xor_select (p : Prop) [Decidable p] (u v : Nat) :
    v ^^^ (flag p * (u ^^^ v)) = if p then u else v := by
  unfold flag
  split
  · rw [Nat.one_mul,Nat.xor_comm u v,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rw [Nat.zero_mul,Nat.xor_zero]
@[word_simp] theorem xor_zero_left (p : Nat) : 0 ^^^ p = p := Nat.zero_xor p
@[word_simp] theorem xor_zero_right (p : Nat) : p ^^^ 0 = p := Nat.xor_zero p
@[word_simp] theorem xor_same (p : Nat) : p ^^^ p = 0 := Nat.xor_self p
@[word_simp] theorem and_same (p : Nat) : p &&& p = p := Nat.and_self p
@[word_simp] theorem or_same (p : Nat) : p ||| p = p := Nat.or_self p
/-- The test of the code whether two words are equal. -/
@[word_simp] theorem xor_eq_zero (u v : Nat) : (u ^^^ v = 0) = (u = v) := by
  refine propext ⟨fun h => ?_,fun h => by rw [h,Nat.xor_self]⟩
  have e : u ^^^ v ^^^ v = 0 ^^^ v := by rw [h]
  rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at e
@[word_simp] theorem zero_eq_xor (u v : Nat) : (0 = u ^^^ v) = (u = v) := by
  rw [show (0 = u ^^^ v) = (u ^^^ v = 0) from propext eq_comm,xor_eq_zero]
/-- The same choice after the test is decided. -/
@[word_simp] theorem xor_back (u v : Nat) : v ^^^ (v ^^^ u) = u := by
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
@[word_simp] theorem xor_back' (u v : Nat) : v ^^^ (u ^^^ v) = u := by rw [Nat.xor_comm u v]; exact xor_back u v
@[word_simp] theorem xor_forth (u v : Nat) : (v ^^^ u) ^^^ v = u := by rw [Nat.xor_comm]; exact xor_back u v
@[word_simp] theorem xor_forth' (u v : Nat) : (u ^^^ v) ^^^ v = u := by rw [Nat.xor_comm]; exact xor_back' u v

/-! ### Fields inside a word -/

theorem or_apart {x y : Nat} (n : Nat) (h : x < 2^n) : x ||| y*2^n = x + y*2^n := by
  rw [Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt h,Nat.add_comm]
/-- The same if the upper part is cut off at `2^k`. -/
theorem or_shifted {x y s k : Nat} (h : s ≤ k) (lt : x < 2^s) : x ||| 2^s*y%2^k = x + 2^s*y%2^k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,Nat.mul_mod_mul_left,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt lt,Nat.add_comm]
theorem or_shifted' {x y s k : Nat} (h : s ≤ k) (lt : x < 2^s) : x ||| y*2^s%2^k = x + y*2^s%2^k := by
  rw [Nat.mul_comm y]; exact or_shifted h lt
theorem or_apart' {x y : Nat} (n : Nat) (h : x < 2^n) : y*2^n ||| x = x + y*2^n := by
  rw [Nat.or_comm]; exact or_apart n h

/-- Fields below others that are joined already, in a word with three or more. -/
theorem or_above {x y : Nat} (s : Nat) (h : x < 2^s) (m : y % 2^s = 0) : x ||| y = x + y := by
  have e : y = y/2^s*2^s := by have := Nat.div_add_mod y (2^s); rw [m,Nat.mul_comm] at this; omega
  rw [e]; exact or_apart s h
theorem or_above' {x y : Nat} (s : Nat) (h : x < 2^s) (m : y % 2^s = 0) : y ||| x = x + y := by
  rw [Nat.or_comm]; exact or_above s h m
theorem mul_above {k : Nat} (z s : Nat) (h : Nat.beq (k % 2^s) 0 = true) : z*k % 2^s = 0 := by
  obtain ⟨c,e⟩ := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
  rw [e,Nat.mul_left_comm]; exact Nat.mul_mod_right ..
theorem lit_above {k : Nat} (s : Nat) (h : Nat.beq (k % 2^s) 0 = true) : k % 2^s = 0 := Nat.eq_of_beq_eq_true h
theorem add_above {x y s : Nat} (hx : x % 2^s = 0) (hy : y % 2^s = 0) : (x+y) % 2^s = 0 := by
  rw [Nat.add_mod,hx,hy]; exact Nat.zero_mod _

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

/-- A multiple of `2^s` below `2^s` is zero, so there is no field to join. -/
theorem or_nothing {x y : Nat} (s : Nat) (h : y*2^s < 2^s) : x ||| y*2^s = x := by
  have : y = 0 := by
    rcases Nat.eq_zero_or_pos y with z | p
    · exact z
    · exact absurd (Nat.le_mul_of_pos_left (2^s) p) (Nat.not_le_of_lt h)
  rw [this,Nat.zero_mul,Nat.or_zero]
theorem or_nothing' {x y : Nat} (s : Nat) (h : y*2^s < 2^s) : y*2^s ||| x = x := by
  rw [Nat.or_comm]; exact or_nothing s h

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

/-- A hole at the lowest bits: only the high part is left, without a remainder by `2^0`. -/
theorem and_hole_low {x : Nat} (w b : Nat) (h : x < 2^w) (fit : b ≤ w) :
    x &&& (2^w-1 - (2^b-1)*2^0) = x/2^b*2^b := by
  rw [and_hole w 0 b h (by omega),Nat.pow_zero,Nat.mod_one,Nat.zero_add,Nat.zero_add]

theorem two_div {n k : Nat} (h : k ≤ n) : 2^n/2^k = 2^(n-k) := Nat.pow_div h (by decide)
theorem same_div {a b c d : Nat} (h : a = c) (g : b = d) : a/b = c/d := by rw [h,g]
theorem same_mod {a b c d : Nat} (h : a = c) (g : b = d) : a%b = c%d := by rw [h,g]
theorem left_lit_le {k x n : Nat} (h : Nat.ble k n = true) : (k+x ≤ n) = (x ≤ n-k) := by
  have := Nat.le_of_ble_eq_true h
  exact propext ⟨fun _ => by omega,fun _ => by omega⟩
theorem le_left_lit (k x n : Nat) : (n ≤ k+x) = (n-k ≤ x) := propext ⟨fun _ => by omega,fun _ => by omega⟩
theorem whole_rest {x m b : Nat} (same : x = b) (small : x < m) : x % m = b := by rw [Nat.mod_eq_of_lt small,same]
theorem whole_rest' {x m b : Nat} (same : x = b) (small : x < m) : b = x % m := (whole_rest same small).symm

theorem low_difference {m a b : Nat} (le : b ≤ a) (small : b ≤ m) : (a%m+m-b)%m = (a-b)%m := by
  rcases Nat.eq_zero_or_pos m with z | pos
  · subst z; simp [Nat.le_zero.mp small]
  · have d := Nat.div_add_mod a m
    have l := Nat.mod_lt a pos
    have e : a-b + m = (a%m+m-b) + m*(a/m) := by omega
    rw [← Nat.add_mod_right (a-b) m,e,Nat.add_mul_mod_self_left]
theorem or_drop {p q : Prop} (h : p → q = True) : (p ∨ q) = q :=
  propext ⟨fun a => a.elim (fun x => h x ▸ trivial) id,.inr⟩
theorem or_drop' {p q : Prop} (h : q → p = True) : (p ∨ q) = p :=
  propext ⟨fun a => a.elim id (fun x => h x ▸ trivial),.inl⟩
theorem and_under {p q r : Prop} (h : p → q = r) : (p ∧ q) = (p ∧ r) :=
  propext ⟨fun a => ⟨a.1,h a.1 ▸ a.2⟩,fun a => ⟨a.1,h a.1 ▸ a.2⟩⟩
theorem and_under' {p q r : Prop} (h : q → p = r) : (p ∧ q) = (r ∧ q) :=
  propext ⟨fun a => ⟨h a.2 ▸ a.1,a.2⟩,fun a => ⟨h a.2 ▸ a.1,a.2⟩⟩
theorem or_under {p q r : Prop} (h : ¬p → q = r) : (p ∨ q) = (p ∨ r) := by
  by_cases c : p
  · simp [c]
  · rw [h c]
theorem ite_under {c : Prop} [Decidable c] {a a' b : Nat} (h : c → a = a') :
    (if c then a else b) = if c then a' else b := by split <;> simp_all
theorem ite_under' {c : Prop} [Decidable c] {a b b' : Nat} (h : ¬c → b = b') :
    (if c then a else b) = if c then a else b' := by split <;> simp_all

/-! ### Facts for the table of bounds -/

theorem lt_hi {a b B P : Nat} (h : a < b) (q : b ≤ B) (e : Nat.beq B (P+1) = true) : a ≤ P := by
  have := Nat.eq_of_beq_eq_true e; omega
theorem pred_hi {a n m : Nat} (h : a < n) (e : Nat.ble n (m+1) = true) : a ≤ m :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true e))
theorem lt_one {a b : Nat} (h : a < b) : 1 ≤ b := Nat.lt_of_le_of_lt (Nat.zero_le a) h
theorem ne_one {a : Nat} (h : ¬a = 0) : 1 ≤ a := Nat.pos_of_ne_zero h
theorem ne_one' {a : Nat} (h : ¬0 = a) : 1 ≤ a := Nat.pos_of_ne_zero (fun e => h e.symm)
theorem part_left {a b c : Nat} (h : a+b ≤ c) : a ≤ c := Nat.le_trans (Nat.le_add_right a b) h
theorem part_right {a b c : Nat} (h : a+b ≤ c) : b ≤ c := Nat.le_trans (Nat.le_add_left b a) h
theorem power_hi {x k b n r : Nat} (h : x^k ≤ b) (hi : b ≤ n) (e : Nat.blt n ((r+1)^k) = true) : x ≤ r :=
  Nat.le_of_not_lt fun g => Nat.lt_irrefl n <|
    Nat.lt_of_lt_of_le (Nat.blt_eq.mp e) (Nat.le_trans (Nat.pow_le_pow_left g k) (Nat.le_trans h hi))
theorem chain_hi {x k b n r : Nat} (h : chain x k ≤ b) (hi : b ≤ n) (e : Nat.blt n ((r+1)^(k+1)) = true) : x ≤ r :=
  power_hi (chain_power x k ▸ h) hi e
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

attribute [word_simp] Math.Convex.Below Math.Convex.gap Math.Convex.slope Math.Poly.eval Math.Poly.deriv
  Math.Convex.order Math.Octave.point List.getD_cons_zero List.getD_cons_succ List.getD_nil

/-- A choice whose arms are written in the other order. -/
@[word_simp] theorem xor_select' (p : Prop) [Decidable p] (u v : Nat) :
    v ^^^ (flag p * (v ^^^ u)) = if p then u else v := by
  rw [Nat.xor_comm v u]; exact xor_select p u v
/-- The same two with the choice on the left. -/
@[word_simp] theorem select_xor (p : Prop) [Decidable p] (u v : Nat) :
    (flag p * (u ^^^ v)) ^^^ v = if p then u else v := by
  rw [Nat.xor_comm]; exact xor_select p u v
@[word_simp] theorem select_xor' (p : Prop) [Decidable p] (u v : Nat) :
    (flag p * (v ^^^ u)) ^^^ v = if p then u else v := by
  rw [Nat.xor_comm]; exact xor_select' p u v

/-- The same four with the flag as the second factor. -/
@[word_simp] theorem xor_choice (p : Prop) [Decidable p] (u v : Nat) :
    v ^^^ ((u ^^^ v) * flag p) = if p then u else v := by
  rw [Nat.mul_comm]; exact xor_select p u v
@[word_simp] theorem xor_choice' (p : Prop) [Decidable p] (u v : Nat) :
    v ^^^ ((v ^^^ u) * flag p) = if p then u else v := by
  rw [Nat.mul_comm]; exact xor_select' p u v
@[word_simp] theorem choice_xor (p : Prop) [Decidable p] (u v : Nat) :
    ((u ^^^ v) * flag p) ^^^ v = if p then u else v := by
  rw [Nat.mul_comm]; exact select_xor p u v
@[word_simp] theorem choice_xor' (p : Prop) [Decidable p] (u v : Nat) :
    ((v ^^^ u) * flag p) ^^^ v = if p then u else v := by
  rw [Nat.mul_comm]; exact select_xor' p u v

/-! ### Shifts of a number in limbs -/

/-- A shift across a limb boundary: `m = p*2^s`. -/
theorem funnel {m p s : Nat} (D : Nat) (pos : 0 < p) (h : Nat.beq (p*2^s) m = true) :
    D%m/p ||| D/m*2^s = D/p := by
  have h := Nat.eq_of_beq_eq_true h
  subst h
  have lt : D%(p*2^s)/p < 2^s := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm (2^s)]
    exact Nat.mod_lt _ (Nat.mul_pos pos (Nat.two_pow_pos s))
  rw [Nat.or_comm,Nat.mul_comm (D/_),← Nat.two_pow_add_eq_or_of_lt lt]
  have e := Nat.div_add_mod D (p*2^s)
  rw [Nat.mul_assoc] at e
  calc _ = (p*(2^s*(D/(p*2^s))) + D%(p*2^s))/p := (Nat.mul_add_div pos _ _).symm
    _ = D/p := by rw [e]
theorem funnel_low {m p s : Nat} (D : Nat) (pos : 0 < p) (h : Nat.beq (p*2^s) m = true) :
    D%m/p ||| D/m*2^s%m = D/p%m := by
  have e := Nat.eq_of_beq_eq_true h
  have f := funnel (D%(m*p)) pos h
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.mul_comm m p,Nat.mod_mul_right_div_self] at f
  rw [← f]
  congr 1
  subst e
  exact Nat.mul_mod_mul_right _ _ _

theorem funnel' {m p s : Nat} (D : Nat) (pos : 0 < p) (h : Nat.beq (p*2^s) m = true) :
    D%m/p ||| 2^s*(D/m) = D/p := by rw [Nat.mul_comm (2^s)]; exact funnel D pos h
theorem funnel_low' {m p s : Nat} (D : Nat) (pos : 0 < p) (h : Nat.beq (p*2^s) m = true) :
    D%m/p ||| 2^s*(D/m)%m = D/p%m := by rw [Nat.mul_comm (2^s)]; exact funnel_low D pos h

/-! ### Comparison by parts -/

theorem parts_lt {m U V : Nat} (pos : 0 < m) : (U/m < V/m ∨ U/m = V/m ∧ U%m < V%m) = (U < V) := by
  have u := Nat.div_add_mod U m
  have v := Nat.div_add_mod V m
  have := Nat.mod_lt U pos
  have := Nat.mod_lt V pos
  apply propext
  constructor
  · rintro (h | ⟨h,l⟩)
    · have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · rw [h] at u; omega
  · intro h
    rcases Nat.lt_or_ge (U/m) (V/m) with l | l
    · exact .inl l
    · have e : U/m = V/m := Nat.le_antisymm (Nat.div_le_div_right (Nat.le_of_lt h)) l
      rw [e] at u
      exact .inr ⟨e,by omega⟩
theorem parts_eq {m U V : Nat} : (U/m = V/m ∧ U%m = V%m) = (U = V) := by
  apply propext
  constructor
  · rintro ⟨h,l⟩
    rw [← Nat.div_add_mod U m,h,l,Nat.div_add_mod]
  · rintro rfl; exact ⟨rfl,rfl⟩
theorem parts_le {m U V : Nat} (pos : 0 < m) : (U/m < V/m ∨ U/m = V/m ∧ U%m ≤ V%m) = (U ≤ V) := by
  have u := Nat.div_add_mod U m
  have v := Nat.div_add_mod V m
  have lt : (U/m < V/m ∨ U/m = V/m ∧ U%m < V%m) = (U < V) := parts_lt pos
  apply propext
  constructor
  · rintro (h | ⟨h,l⟩)
    · exact Nat.le_of_lt (lt.mp (.inl h))
    · rw [h] at u; omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rcases lt.mpr h with h | ⟨h,l⟩
      · exact .inl h
      · exact .inr ⟨h,Nat.le_of_lt l⟩
    · exact .inr ⟨rfl,Nat.le_refl _⟩

private theorem middle {m n k : Nat} (h : Nat.beq (m*n) k = true) (U : Nat) :
    U/m%n = U%k/m ∧ U%m = U%k%m := by
  rw [← Nat.eq_of_beq_eq_true h,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
  exact ⟨rfl,rfl⟩
theorem middle_lt {m n k U V : Nat} (pos : 0 < m) (h : Nat.beq (m*n) k = true) :
    (U/m%n < V/m%n ∨ U/m%n = V/m%n ∧ U%m < V%m) = (U%k < V%k) := by
  rw [(middle h U).1,(middle h V).1,(middle h U).2,(middle h V).2,parts_lt pos]
theorem middle_le {m n k U V : Nat} (pos : 0 < m) (h : Nat.beq (m*n) k = true) :
    (U/m%n < V/m%n ∨ U/m%n = V/m%n ∧ U%m ≤ V%m) = (U%k ≤ V%k) := by
  rw [(middle h U).1,(middle h V).1,(middle h U).2,(middle h V).2,parts_le pos]
theorem middle_eq {m n k U V : Nat} (h : Nat.beq (m*n) k = true) :
    (U/m%n = V/m%n ∧ U%m = V%m) = (U%k = V%k) := by
  rw [(middle h U).1,(middle h V).1,(middle h U).2,(middle h V).2,parts_eq]

/-! ### Differences by parts -/

private theorem borrow_le {k a b : Nat} (pos : 0 < k) (le : b ≤ a) : flag (a%k < b%k) ≤ a/k - b/k := by
  unfold flag
  split
  · next lt =>
    have x := Nat.div_add_mod a k
    have y := Nat.div_add_mod b k
    have qp : b/k ≤ a/k := Nat.div_le_div_right le
    rcases Nat.lt_or_eq_of_le qp with h | h
    · omega
    · rw [h] at y; omega
  · exact Nat.zero_le _
/-- The word above `k` of a difference, with the borrow from the part below `k`. -/
theorem sub_part {m k a b : Nat} (pos : 0 < k) (word : 0 < m) (le : b ≤ a) :
    ((a/k - b/k)%m + m - flag (a%k < b%k))%m = (a-b)/k%m := by
  rw [low_difference (borrow_le pos le) (Nat.le_trans (hi_flag _) word),high_difference pos le]
theorem sub_part_small {m k a b : Nat} (word : 0 < m) (hb : b < k) (le : b ≤ a) :
    (a/k%m + m - flag (a%k < b))%m = (a-b)/k%m := by
  have := sub_part (m := m) (Nat.zero_lt_of_lt hb) word le
  rwa [Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt hb,Nat.sub_zero] at this
/-- The same when the difference of the parts is not reduced. -/
theorem sub_part_top {m k a b : Nat} (pos : 0 < k) (word : 0 < m) (le : b ≤ a) (h : a/k - b/k < m) :
    (a/k - b/k + m - flag (a%k < b%k))%m = (a-b)/k%m := by
  have := sub_part pos word le
  rwa [Nat.mod_eq_of_lt h] at this
theorem sub_part_small_top {m k a b : Nat} (word : 0 < m) (hb : b < k) (le : b ≤ a) (h : a/k < m) :
    (a/k + m - flag (a%k < b))%m = (a-b)/k%m := by
  have := sub_part_small word hb le
  rwa [Nat.mod_eq_of_lt h] at this
/-- The word above `k` of a difference: the words `p` and `q` above `k` less the borrow `t` of the parts below. -/
theorem upper_word {m k a b p q t z : Nat} (pos : 0 < k) (word : 0 < m) (hz : z = m+p) (hp : p%m = a/k%m) (hq : q = b/k%m)
    (le : b ≤ a) (ht : t = flag (a%k < b%k)) : (z - q - t)%m = (a-b)/k%m := by
  have f := borrow_le pos le
  have one := hi_flag (a%k < b%k)
  rw [← high_difference pos le,← ht]
  rw [← ht] at f one
  subst hz
  have x := Nat.div_add_mod p m
  have y := Nat.div_add_mod (a/k) m
  have z := Nat.div_add_mod (b/k) m
  have w := Nat.mod_lt (b/k) word
  have q' : b/k ≤ a/k := Nat.div_le_div_right le
  have key : m + p - q - t + m*(a/k/m) = a/k - b/k - t + m*(1 + p/m + b/k/m) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega
  rw [← Nat.add_mul_mod_self_left _ m (a/k/m),key,Nat.add_mul_mod_self_left]
/-- The same if the subtrahend is a word. -/
theorem upper_word_small {m k a b p t z : Nat} (small : b < k) (word : 0 < m) (hz : z = m+p) (hp : p%m = a/k%m)
    (le : b ≤ a) (ht : t = flag (a%k < b)) : (z - t)%m = (a-b)/k%m := by
  have := upper_word (m := m) (q := 0) (t := t) (Nat.zero_lt_of_lt small) word hz hp
    (by rw [Nat.div_eq_of_lt small,Nat.zero_mod]) le (by rw [Nat.mod_eq_of_lt small]; exact ht)
  rwa [Nat.sub_zero] at this
theorem borrows {p : Prop} [Decidable p] (h : p) : 1 = flag p := ((flag_eq_one p).mpr h).symm
/-- The borrow of a number less one. -/
private theorem borrow_one (u : Nat) : flag (u = 0) = flag (u < 1) := by unfold flag; simp only [Nat.lt_one_iff]
theorem sub_part_one {m k a : Nat} (word : 0 < m) (hb : 1 < k) (le : 1 ≤ a) :
    (a/k%m + m - flag (a%k = 0))%m = (a-1)/k%m := by rw [borrow_one]; exact sub_part_small word hb le
theorem sub_part_one_top {m k a : Nat} (word : 0 < m) (hb : 1 < k) (le : 1 ≤ a) (h : a/k < m) :
    (a/k + m - flag (a%k = 0))%m = (a-1)/k%m := by rw [borrow_one]; exact sub_part_small_top word hb le h

/-! Long division of a double word: the high word is reduced first. -/
@[word_simp] theorem rest (x d : Nat) : x - x/d*d = x%d := by rw [Nat.mod_def,Nat.mul_comm]
@[word_simp] theorem rest' (x d : Nat) : x - d*(x/d) = x%d := (Nat.mod_def x d).symm
@[word_simp] theorem rest_high (x m d : Nat) : x/m - x/(m*d)*d = x/m%d := by rw [← Nat.div_div_eq_div_mul]; exact rest _ _
@[word_simp] theorem rest_high' (x m d : Nat) : x/m - d*(x/(m*d)) = x/m%d := by rw [Nat.mul_comm d]; exact rest_high x m d

private theorem long (x m d : Nat) : x = d*(m*(x/m/d)) + (m*(x/m%d) + x%m) := by
  calc x = m*(x/m) + x%m := (Nat.div_add_mod x m).symm
    _ = m*(d*(x/m/d) + x/m%d) + x%m := by rw [Nat.div_add_mod (x/m) d]
    _ = _ := by rw [Nat.mul_add,Nat.mul_left_comm,Nat.add_assoc]

@[word_simp] theorem long_div {x m d : Nat} (pos : 0 < m) : (m*(x/m%d) + x%m)/d = x/d%m := by
  by_cases h : d = 0
  · subst h; simp
  have hd := Nat.pos_of_ne_zero h
  conv => rhs; rw [long x m d]
  rw [Nat.mul_add_div hd,Nat.mul_add_mod]
  refine (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ?_)).symm
  have a := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (Nat.mod_lt (x/m) hd))
  have b := Nat.mod_lt x pos
  rw [Nat.mul_succ,Nat.mul_comm m d] at a
  omega
@[word_simp] theorem long_mod {x m d : Nat} : (m*(x/m%d) + x%m)%d = x%d := by
  conv => rhs; rw [long x m d]
  rw [Nat.mul_add_mod]

theorem lt_flag {x : Nat} {p : Prop} [Decidable p] : (x < flag p) = (x = 0 ∧ p) := by
  unfold flag
  split <;> simp_all [Nat.lt_one_iff]
theorem difference_zero {m a b : Nat} (le : b ≤ a) : ((a-b)%m = 0) = (a%m = b%m) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  apply propext
  constructor
  · intro h; rw [Nat.add_mod,h,Nat.add_zero,Nat.mod_mod]
  · intro h
    have := Nat.sub_mod_eq_zero_of_mod_eq h
    rwa [Nat.add_sub_cancel_left] at this

end Hence.Core.Tactic
