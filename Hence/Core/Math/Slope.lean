import Hence.Core.Math.Cut

/-!
Conditions that can only turn from true to false, read off their form: what rises stands on the left of a
comparison and what falls on the right. The test of a search is written this way. Its polynomial need not be expanded.
-/
namespace Hence.Core.Math

def Rises (f : Nat → Nat) : Prop := ∀ a b, a ≤ b → f a ≤ f b
def Falls (f : Nat → Nat) : Prop := ∀ a b, a ≤ b → f b ≤ f a

namespace Rises
variable {f g : Nat → Nat}
theorem const (c : Nat) : Rises fun _ => c := fun _ _ _ => Nat.le_refl c
theorem id : Rises fun z => z := fun _ _ h => h
theorem add (hf : Rises f) (hg : Rises g) : Rises fun z => f z + g z := fun a b h => Nat.add_le_add (hf a b h) (hg a b h)
theorem mul (hf : Rises f) (hg : Rises g) : Rises fun z => f z * g z := fun a b h => Nat.mul_le_mul (hf a b h) (hg a b h)
theorem sub (hf : Rises f) (hg : Falls g) : Rises fun z => f z - g z := fun a b h => Nat.le_trans (Nat.sub_le_sub_right (hf a b h) _) (Nat.sub_le_sub_left (hg a b h) _)
theorem div (hf : Rises f) (c : Nat) : Rises fun z => f z / c := fun a b h => Nat.div_le_div_right (hf a b h)
theorem pow (hf : Rises f) (n : Nat) : Rises fun z => f z ^ n := fun a b h => Nat.pow_le_pow_left (hf a b h) n
end Rises

namespace Falls
variable {f g : Nat → Nat}
theorem const (c : Nat) : Falls fun _ => c := fun _ _ _ => Nat.le_refl c
theorem add (hf : Falls f) (hg : Falls g) : Falls fun z => f z + g z := fun a b h => Nat.add_le_add (hf a b h) (hg a b h)
theorem mul (hf : Falls f) (hg : Falls g) : Falls fun z => f z * g z := fun a b h => Nat.mul_le_mul (hf a b h) (hg a b h)
theorem sub (hf : Falls f) (hg : Rises g) : Falls fun z => f z - g z := fun a b h => Nat.le_trans (Nat.sub_le_sub_right (hf a b h) _) (Nat.sub_le_sub_left (hg a b h) _)
theorem div (hf : Falls f) (c : Nat) : Falls fun z => f z / c := fun a b h => Nat.div_le_div_right (hf a b h)
theorem pow (hf : Falls f) (n : Nat) : Falls fun z => f z ^ n := fun a b h => Nat.pow_le_pow_left (hf a b h) n
end Falls

namespace Down
variable {f g : Nat → Nat} {P Q : Nat → Prop}
theorem const (p : Prop) : Down fun _ => p := fun _ _ _ h => h
theorem le (hf : Rises f) (hg : Falls g) : Down fun z => f z ≤ g z :=
  fun a b h p => Nat.le_trans (hf a b h) (Nat.le_trans p (hg a b h))
theorem lt (hf : Rises f) (hg : Falls g) : Down fun z => f z < g z :=
  fun a b h p => Nat.lt_of_le_of_lt (hf a b h) (Nat.lt_of_lt_of_le p (hg a b h))
theorem and (hp : Down P) (hq : Down Q) : Down fun z => P z ∧ Q z := fun a b h p => ⟨hp a b h p.1,hq a b h p.2⟩
theorem or (hp : Down P) (hq : Down Q) : Down fun z => P z ∨ Q z := fun a b h p => p.imp (hp a b h) (hq a b h)
end Down

/-! A difference with a factor, and the same comparison without a subtraction. -/

theorem lt_apart {x y f a b : Nat} (e : y = f*(b-a)) : a < b ∧ x < y ↔ x + f*a < f*b := by
  subst e
  constructor
  · rintro ⟨l,h⟩
    have : f*(b-a) + f*a = f*b := by rw [← Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt l)]
    omega
  · intro h
    have l : a < b := by
      apply Nat.lt_of_not_le
      intro le
      have := Nat.mul_le_mul_left f le
      omega
    have : f*(b-a) + f*a = f*b := by rw [← Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt l)]
    exact ⟨l,by omega⟩

theorem le_apart {x y f a b : Nat} (e : y = f*(b-a)) (pos : 0 < f) : a ≤ b ∧ x ≤ y ↔ x + f*a ≤ f*b := by
  subst e
  constructor
  · rintro ⟨l,h⟩
    have : f*(b-a) + f*a = f*b := by rw [← Nat.mul_add,Nat.sub_add_cancel l]
    omega
  · intro h
    have l : a ≤ b := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ x) h) pos
    have : f*(b-a) + f*a = f*b := by rw [← Nat.mul_add,Nat.sub_add_cancel l]
    exact ⟨l,by omega⟩

/-- The factor may be zero if the left side vanishes only where `a` does: then only zero passes, on both sides. -/
theorem le_apart_zero {x y f a b : Nat} (e : y = f*(b-a)) (gone : x = 0 → a = 0) : a ≤ b ∧ x ≤ y ↔ x + f*a ≤ f*b := by
  rcases Nat.eq_zero_or_pos f with zero | pos
  · subst zero
    subst e
    constructor
    · rintro ⟨_,h⟩
      omega
    · intro h
      have z : x = 0 := by omega
      exact ⟨gone z ▸ Nat.zero_le b,by omega⟩
  · exact le_apart e pos

/-- A surplus counts only where there is one, since the limit is not negative. -/
theorem surplus_le {y f a b c r : Nat} (e : y = f*(a-b)) (fits : c ≤ r) : y + c ≤ r ↔ f*a + c ≤ f*b + r := by
  subst e
  by_cases l : b ≤ a
  · have : f*(a-b) + f*b = f*a := by rw [← Nat.mul_add,Nat.sub_add_cancel l]
    omega
  · have := Nat.mul_le_mul_left f (Nat.le_of_not_le l)
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le l),Nat.mul_zero]
    omega
theorem surplus_lt {y f a b r : Nat} (e : y = f*(a-b)) (pos : 0 < r) : y < r ↔ f*a < f*b + r := by
  have := surplus_le (c := 1) (r := r) e pos
  omega

/-! The value of a test is 0 or 1. -/
theorem bit_ite (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by split <;> decide
theorem bit_and {a b : Nat} (h : a ≤ 1) (_k : b ≤ 1) : a &&& b ≤ 1 := Nat.le_trans Nat.and_le_left h
theorem bit_or {a b : Nat} (h : a ≤ 1) (k : b ≤ 1) : a ||| b ≤ 1 :=
  Nat.le_of_lt_succ (Nat.or_lt_two_pow (n := 1) (Nat.lt_succ_of_le h) (Nat.lt_succ_of_le k))
theorem bit_cases {a : Nat} (h : a ≤ 1) : a = 0 ∨ a = 1 := by omega

/-! A factor of a product. -/
theorem factor_self (d : Nat) : d = 1*d := (Nat.one_mul d).symm
theorem factor_left {u v f d : Nat} (e : u = f*d) : u*v = (f*v)*d := by rw [e,Nat.mul_right_comm]
theorem factor_right {u v f d : Nat} (e : v = f*d) : u*v = (u*f)*d := by rw [e,Nat.mul_assoc]

namespace Halving
variable {P Q : Nat → Prop} {lo hi H : Nat}

/-- The start in an interval of any width. If a guess has been tested, then it is short. -/
theorem start_at (order : lo < hi) (within : hi ≤ H) (yes : P lo) (no : ¬ P hi) : Inv P H lo hi := ⟨order,within,yes,no⟩

/-- The bound that another search leaves is the last number, if it passes. -/
theorem of_top {Q R : Nat → Prop} {x : Nat} (top : Top Q x) (form : ∀ z, P z ↔ R z)
    (here : Q x) (within : x+1 ≤ H) (same : ∀ z, R z ↔ Q z) : Inv P H x (x+1) := by
  have all : ∀ z, P z ↔ Q z := fun z => (form z).trans (same z)
  exact ⟨Nat.lt_succ_self x,within,(all x).mpr here,fun h => Nat.not_succ_le_self x (top _ ((all _).mp h))⟩

/-- What the search says about a condition in another form. -/
theorem greatest {R : Nat → Prop} {x : Nat} (i : Inv P H lo hi) (done : hi - lo = 1) (down : Down P)
    (form : ∀ z, P z ↔ R z) (here : x = lo) (same : ∀ z, R z ↔ Q z) : IsMax Q x :=
  here ▸ (exit down i done).1.congr fun z => (form z).trans (same z)
theorem least {R : Nat → Prop} {x : Nat} (i : Inv P H lo hi) (done : hi - lo = 1) (down : Down P)
    (form : ∀ z, P z ↔ R z) (here : x = hi) (same : ∀ z, ¬ R z ↔ Q z) : IsMin Q x :=
  here ▸ (exit down i done).2.congr fun z => (not_congr (form z)).trans (same z)
end Halving
end Hence.Core.Math
