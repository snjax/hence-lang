import Hence.Core.Math.Slope

/-!
The root of a number by the rule `(x + n/x)/2`, and the solution of an equation of degree two in one root.
-/
namespace Hence.Core.Math

theorem square_add (a b : Nat) : (a+b)*(a+b) = a*a + 2*(a*b) + b*b := by
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]; omega

namespace Babylon

/-- One step towards the root of `n`. -/
def step (n x : Nat) : Nat := (x + n/x)/2

/-- Four times a product is at most the square of the sum. -/
private theorem mean (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (a+(a+d))*(a+(a+d)) = 4*(a*(a+d)) + d*d := by
      rw [show a+(a+d) = 2*a+d by omega,square_add,Nat.mul_add a a d]
      rw [show 2*a*(2*a) = 4*(a*a) by rw [Nat.mul_mul_mul_comm],show 2*a*d = 2*(a*d) by rw [Nat.mul_assoc]]
      omega
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (b+d+b)*(b+d+b) = 4*((b+d)*b) + d*d := by
      rw [show b+d+b = 2*b+d by omega,square_add,Nat.add_mul b d b]
      rw [show 2*b*(2*b) = 4*(b*b) by rw [Nat.mul_mul_mul_comm],show 2*b*d = 2*(d*b) by rw [Nat.mul_assoc,Nat.mul_comm b d]]
      omega
    omega

/-- After a step from any start the number is not below the root. -/
theorem above {n x : Nat} (pos : 0 < x) : n < (step n x + 1)*(step n x + 1) := by
  have a : n < x*(n/x+1) := Nat.lt_mul_div_succ n pos
  have b := mean x (n/x+1)
  have c : x + (n/x+1) ≤ 2*(step n x + 1) := by unfold step; omega
  have d := Nat.mul_le_mul c c
  rw [Nat.mul_mul_mul_comm] at d
  omega

/-- A step from above halves the distance to the root `r`. -/
theorem halves {n x r : Nat} (top : n < (r+1)*(r+1)) (over : r < x) : step n x ≤ r + (x-r)/2 := by
  have : n/x ≤ r := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt over)]
    exact Nat.lt_of_lt_of_le top (Nat.mul_le_mul_left _ over)
  unfold step; omega

/-- The root of `n`, rounded down. -/
def root : Nat → Nat
  | 0 => 0
  | n+1 => if (root n + 1)*(root n + 1) ≤ n+1 then root n + 1 else root n

theorem root_spec (n : Nat) : root n*root n ≤ n ∧ n < (root n + 1)*(root n + 1) := by
  induction n with
  | zero => decide
  | succ n i =>
    unfold root
    split
    · rename_i h
      refine ⟨h,?_⟩
      have := square_add (root n + 1) 1
      omega
    · rename_i h
      exact ⟨by omega,by omega⟩

/-- `s` is the root of `n`, rounded down. -/
def Is (n s : Nat) : Prop := s*s ≤ n ∧ n < (s+1)*(s+1)

/-- The same from another search for the root. -/
theorem Is.of {Q : Nat → Prop} {n s : Nat} (top : Top Q s) (here : s*s ≤ n) (form : ∀ z, z*z ≤ n → Q z) : Is n s := by
  refine ⟨here,Nat.lt_of_not_le fun h => ?_⟩
  exact Nat.not_succ_le_self s (top _ (form _ h))

/-- Near the root the distance is squared. -/
theorem squares {n x r : Nat} (pos : 0 < x) (top : n < (r+1)*(r+1)) (le : r ≤ x) :
    2*(r*(step n x - r)) ≤ (x-r)*(x-r) + 2*r := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  rcases Nat.le_total (step n (r+e)) r with h | h
  · rw [Nat.sub_eq_zero_of_le h]; omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd,Nat.add_sub_cancel_left]
  have q := Nat.mul_div_le n (r+e)
  have two : 2*step n (r+e) ≤ r+e + n/(r+e) := by unfold step; omega
  rw [hd] at two
  have m := Nat.mul_le_mul_left (r+e) two
  have s1 : (r+1)*(r+1) = r*r + 2*r + 1 := by rw [Nat.add_mul,Nat.mul_add]; omega
  have : (r+e)*(2*(r+d)) = 2*(r*r) + 2*(r*e) + 2*(r*d) + 2*(e*d) := by
    rw [Nat.mul_left_comm,Nat.add_mul,Nat.mul_add r,Nat.mul_add e,Nat.mul_comm e r]; omega
  have t : (r+e)*(r+e + n/(r+e)) = r*r + 2*(r*e) + e*e + (r+e)*(n/(r+e)) := by
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm e r]; omega
  rw [this,t] at m
  omega

end Babylon

/-- Which numbers have a square of at most `N`. -/
private theorem root_iff {s N e : Nat} (low : s*s ≤ N) (high : N < (s+1)*(s+1)) : e*e ≤ N ↔ e ≤ s := by
  constructor
  · intro h
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_le
    intro le
    have := Nat.mul_le_mul le le
    simp only [Nat.succ_eq_add_one] at this
    omega
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul h h) low

/-- With `s` the root of `(p-q)^2 + 4aC`, rounded down, the solutions of `a*z^2 + p*z ≤ q*z + C` are the numbers up to
`(s+q-p)/(2a)`. -/
theorem quadratic {a p q C s z : Nat} (pos : 0 < a)
    (low : s*s ≤ (p-q)*(p-q) + (q-p)*(q-p) + 4*(a*C)) (high : (p-q)*(p-q) + (q-p)*(q-p) + 4*(a*C) < (s+1)*(s+1)) :
    a*(z*z) + p*z ≤ q*z + C ↔ z ≤ (s+q-p)/(2*a) := by
  have root := fun e => root_iff (e := e) low high
  have scale : ∀ x y : Nat, x ≤ y ↔ 4*(a*x) ≤ 4*(a*y) := fun x y => by
    constructor
    · intro h; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left a h)
    · intro h; exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h (by decide : 0 < 4)) pos
  have whole : 4*(a*(a*(z*z))) = (2*a*z)*(2*a*z) := by
    rw [show 2*a*z = 2*(a*z) from Nat.mul_assoc 2 a z,Nat.mul_mul_mul_comm 2 (a*z) 2 (a*z),
      Nat.mul_mul_mul_comm a z a z,Nat.mul_assoc a a (z*z)]
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*a),Nat.mul_comm z (2*a)]
  rcases Nat.le_total q p with h | h
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    have none : q - (q+b) = 0 := by omega
    rw [none,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.add_zero] at root
    have big : b ≤ s := (root b).mp (by omega)
    have square : (2*a*z+b)*(2*a*z+b) = 4*(a*(a*(z*z)+b*z)) + b*b := by
      rw [square_add,← whole,Nat.mul_add a,Nat.mul_add 4]
      have : 2*(2*a*z*b) = 4*(a*(b*z)) := by
        rw [Nat.mul_assoc (2*a) z b,Nat.mul_assoc 2 a (z*b),← Nat.mul_assoc 2 2,Nat.mul_comm z b]
      omega
    have main := root (2*a*z+b)
    rw [square] at main
    have := scale (a*(z*z)+b*z) C
    rw [Nat.add_mul]
    omega
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    have none : p - (p+b) = 0 := by omega
    rw [none,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.zero_add] at root
    rw [Nat.add_mul]
    rcases Nat.le_total (2*a*z) b with small | large
    · have : a*(z*z) ≤ b*z := by
        have := Nat.mul_le_mul_right z small
        have : 2*a*z*z = 2*(a*(z*z)) := by rw [Nat.mul_assoc (2*a) z z,Nat.mul_assoc 2 a (z*z)]
        omega
      omega
    · obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le large
      -- (b+e)^2 + b^2 = 2*b*(b+e) + e^2
      have square : (2*a*z)*(2*a*z) + b*b = 4*(a*(b*z)) + e*e := by
        have : 4*(a*(b*z)) = 2*(b*(2*a*z)) := by
          rw [Nat.mul_left_comm b (2*a) z,Nat.mul_assoc 2 a (b*z),← Nat.mul_assoc 2 2]
        rw [this,he,square_add,Nat.mul_add b b e]
        omega
      have main := root e
      have := scale (a*(z*z)) (b*z+C)
      rw [Nat.mul_add a (b*z) C,Nat.mul_add 4 (a*(b*z)),whole] at this
      omega

/-- A quotient on one side of a comparison. -/
theorem le_add_div {X Y R F : Nat} (pos : 0 < F) : X ≤ Y + R/F ↔ F*X ≤ F*Y + R := by
  rcases Nat.le_total X Y with h | h
  · exact ⟨fun _ => Nat.le_trans (Nat.mul_le_mul_left F h) (Nat.le_add_right _ _),
      fun _ => Nat.le_trans h (Nat.le_add_right _ _)⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.mul_add,Nat.add_le_add_iff_left,Nat.add_le_add_iff_left,Nat.le_div_iff_mul_le pos,Nat.mul_comm d F]

theorem Babylon.Is.reach {n s p q c : Nat} (root : Babylon.Is n s) (number : n = (p-q)*(p-q) + (q-p)*(q-p) + c) : p ≤ s+q := by
  have : p-q ≤ s := (root_iff root.1 root.2).mp (by omega)
  omega

/-- The greatest solution of a condition of degree two. -/
theorem Babylon.Is.greatest {P : Nat → Prop} {n a p q c r s y : Nat} (root : Babylon.Is n s) (pos : 0 < a) (some : c ≤ r)
    (same : ∀ z, P z ↔ a*(z*z) + p*z + c ≤ q*z + r) (number : n = (p-q)*(p-q) + (q-p)*(q-p) + 4*(a*(r-c)))
    (here : p ≤ s+q → y = (s+q-p)/(2*a)) : IsMax P y := by
  have all : ∀ z, P z ↔ z ≤ y := fun z => by
    rw [here (root.reach number),← Math.quadratic pos (number ▸ root.1) (number ▸ root.2),same z]
    omega
  exact ⟨(all y).mpr (Nat.le_refl y),fun z h => (all z).mp h⟩

/-- The least number that fails it. -/
theorem Babylon.Is.least {P : Nat → Prop} {n a p q c r s y : Nat} (root : Babylon.Is n s) (pos : 0 < a) (some : c ≤ r)
    (same : ∀ z, P z ↔ q*z + r < a*(z*z) + p*z + c) (number : n = (p-q)*(p-q) + (q-p)*(q-p) + 4*(a*(r-c)))
    (here : p ≤ s+q → y = (s+q-p)/(2*a) + 1) : IsMin P y := by
  have all : ∀ z, P z ↔ y ≤ z := fun z => by
    have := @Math.quadratic a p q (r-c) s z pos (number ▸ root.1) (number ▸ root.2)
    rw [same z,here (root.reach number)]
    omega
  exact ⟨(all y).mpr (Nat.le_refl y),fun z h => (all z).mp h⟩

/-- The last number that passes a test of degree two. -/
theorem Halving.quadratic {P : Nat → Prop} {H n a p q F R s y : Nat} (pos : 0 < a) (more : 0 < F) (root : Babylon.Is n s)
    (number : n = (p-q)*(p-q) + (q-p)*(q-p) + 4*(a*(R/F))) (here : p ≤ s+q → y = (s+q-p)/(2*a)) (size : ¬ P H) (same : ∀ z, P z ↔ F*(a*(z*z)+p*z) ≤ F*(q*z) + R) :
    Halving.Inv P H y (y+1) := by
  have all : ∀ z, P z ↔ z ≤ y := fun z => by
    rw [same z,← le_add_div more,Math.quadratic pos (number ▸ root.1) (number ▸ root.2),here (root.reach number)]
  exact ⟨Nat.lt_succ_self y,Nat.lt_of_not_le fun h => size ((all H).mpr h),(all y).mpr (Nat.le_refl y),fun h => Nat.not_succ_le_self y ((all (y+1)).mp h)⟩

/-- The same for a surplus with a common factor below a limit, the form in which the code tests it. -/
theorem Halving.quadratic_lt {Y f A B : Nat → Nat} {H n a p q F r s y : Nat} (pos : 0 < a) (more : 0 < F) (some : 0 < r)
    (root : Babylon.Is n s) (number : n = (p-q)*(p-q) + (q-p)*(q-p) + 4*(a*((r-1)/F)))
    (here : p ≤ s+q → y = (s+q-p)/(2*a)) (size : ¬ Y H < r) (form : ∀ z, Y z = f z*(A z - B z))
    (up : ∀ z, f z*A z = F*(a*(z*z)+p*z)) (down : ∀ z, f z*B z = F*(q*z)) : Halving.Inv (fun z => Y z < r) H y (y+1) :=
  Halving.quadratic pos more root number here size fun z => by
    rw [surplus_lt (form z) some,up z,down z]
    omega
theorem Halving.quadratic_le {Y f A B : Nat → Nat} {H n a p q F c r s y : Nat} (pos : 0 < a) (more : 0 < F) (some : c ≤ r)
    (root : Babylon.Is n s) (number : n = (p-q)*(p-q) + (q-p)*(q-p) + 4*(a*((r-c)/F)))
    (here : p ≤ s+q → y = (s+q-p)/(2*a)) (size : ¬ Y H + c ≤ r) (form : ∀ z, Y z = f z*(A z - B z))
    (up : ∀ z, f z*A z = F*(a*(z*z)+p*z)) (down : ∀ z, f z*B z = F*(q*z)) : Halving.Inv (fun z => Y z + c ≤ r) H y (y+1) :=
  Halving.quadratic pos more root number here size fun z => by
    rw [surplus_le (form z) some,up z,down z]
    omega

end Hence.Core.Math
