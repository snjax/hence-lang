import Hence.Core.Exec.Refuse

/-! The least and the greatest solution of a linear inequality with the unknown on both sides.

The rules next to `Spec.choice` know `n * a ≤ b` and `b ≤ n * a`. Here both sides may be any sums and
products in which the unknown stands at most once in each product, such as `b * (c * x + d * n) ≤ d * n * y`.
They are brought into the form `A + n * B ≤ D + n * C`, and its solution is one quotient. -/
namespace Hence.Core
namespace Spec
variable {A B C D : Nat} {P : Nat → Prop}

theorem line_const (e n : Nat) : e = e + n * 0 := rfl
theorem line_var (n : Nat) : n = 0 + n * 1 := by omega
theorem line_add {a b n : Nat} (h : a = A + n * B) (k : b = C + n * D) : a + b = (A + C) + n * (B + D) := by
  rw [h,k,Nat.mul_add]; omega
theorem line_mul {a n : Nat} (c : Nat) (h : a = A + n * B) : a * c = A * c + n * (B * c) := by
  rw [h,Nat.add_mul,Nat.mul_assoc]
theorem line_mul' {a n : Nat} (c : Nat) (h : a = A + n * B) : c * a = c * A + n * (c * B) := by
  rw [h,Nat.mul_add,Nat.mul_left_comm]
theorem line_eq {a n A' B' : Nat} (h : a = A + n * B) (i : A = A') (j : B = B') : a = A' + n * B' := i ▸ j ▸ h
theorem line_le {a b n : Nat} (h : a = A + n * B) (k : b = D + n * C) : a ≤ b ↔ A + n * B ≤ D + n * C := by rw [h,k]

/-- The unknown on one side, if its factor is greater there. -/
theorem line_up {n : Nat} (h : B < C) : A + n * B ≤ D + n * C ↔ A - D ≤ n * (C - B) := by
  have := Nat.mul_le_mul_left n (Nat.le_of_lt h)
  rw [Nat.mul_sub]; omega

theorem line_none {n : Nat} (h : ¬ A ≤ D) (k : ¬ B < C) : ¬ A + n * B ≤ D + n * C := by
  have := Nat.mul_le_mul_left n (Nat.le_of_not_lt k); omega

theorem picks_min_line (h : ∀ n, P n ↔ A + n * B ≤ D + n * C) (n : Nat) : Choice.least.Picks P n ↔
    (¬ A ≤ D → B < C) ∧ n = if A ≤ D then 0 else 1 + (A - D - 1) / (C - B) := by
  by_cases a : A ≤ D
  · have picks : Choice.least.Picks P 0 := ⟨(h 0).mpr (by omega),fun _ _ => Nat.zero_le _⟩
    rw [ite_eq_left a]
    exact ⟨fun k => ⟨fun x => absurd a x,k.unique picks⟩,fun k => k.2 ▸ picks⟩
  · rw [ite_eq_right a]
    by_cases b : B < C
    · have picks : Choice.least.Picks P (1 + (A - D - 1) / (C - B)) := by
        have e := ((picks_min_mul (C - B) (A - D) _).mpr ⟨fun _ => by omega,rfl⟩)
        rw [ite_eq_right (show ¬ A - D = 0 by omega)] at e
        exact ⟨(h _).mpr ((line_up b).mpr e.1),fun m k => e.2 m ((line_up b).mp ((h m).mp k))⟩
      exact ⟨fun k => ⟨fun _ => b,k.unique picks⟩,fun k => k.2 ▸ picks⟩
    · exact ⟨fun k => absurd ((h n).mp k.1) (line_none a b),fun k => absurd (k.1 a) b⟩

theorem picks_max_line (h : ∀ n, P n ↔ A + n * B ≤ D + n * C) (n : Nat) : Choice.greatest.Picks P n ↔
    (C < B ∧ A ≤ D) ∧ n = (D - A) / (B - C) := by
  by_cases b : C < B
  · have e (m : Nat) : P m ↔ A ≤ D ∧ m * (B - C) ≤ D - A := by
      have := Nat.mul_le_mul_left m (Nat.le_of_lt b)
      rw [h,Nat.mul_sub]; omega
    by_cases a : A ≤ D
    · have f := (picks_max_mul (B - C) (D - A) ((D - A) / (B - C))).mpr ⟨by omega,rfl⟩
      have picks : Choice.greatest.Picks P ((D - A) / (B - C)) :=
        ⟨(e _).mpr ⟨a,f.1⟩,fun m k => f.2 m ((e m).mp k).2⟩
      exact ⟨fun k => ⟨⟨b,a⟩,k.unique picks⟩,fun k => k.2 ▸ picks⟩
    · exact ⟨fun k => absurd ((e n).mp k.1).1 a,fun k => absurd k.1.2 a⟩
  · refine ⟨fun k => ?_,fun k => absurd k.1.1 b⟩
    have := k.2 (n+1) ((h _).mpr (by
      have := (h n).mp k.1
      rw [Nat.add_mul,Nat.add_mul]; omega))
    omega

theorem min_line (h : ∀ n, P n ↔ A + n * B ≤ D + n * C) (next : Nat → Flow) : choice .least P next =
    if ¬ A ≤ D → B < C then named (if A ≤ D then 0 else 1 + (A - D - 1) / (C - B)) next else .fail .empty := by
  split
  · next k => exact choice_eq ((picks_min_line h _).mpr ⟨k,rfl⟩)
  · next k => exact choice_none (fun n x => k ((picks_min_line h n).mp x).1) (by decide)

theorem max_line (h : ∀ n, P n ↔ A + n * B ≤ D + n * C) (next : Nat → Flow) : choice .greatest P next =
    if C < B ∧ A ≤ D then named ((D - A) / (B - C)) next else .fail .empty := by
  split
  · next k => exact choice_eq ((picks_max_line h _).mpr ⟨k,rfl⟩)
  · next k => exact choice_none (fun n x => k ((picks_max_line h n).mp x).1) (by decide)

/-! Several inequalities can limit one unknown. Each of them says `S ∧ (T → n ≤ R)`: it can hold at all, and it limits the
unknown unless its factor is zero. Two of them together say the same with other `S`, `T` and `R`. The limits from below
of a least number are `S ∧ L ≤ n`. -/

section
variable {S S' T T' : Prop} {R R' L L' : Nat} {Q Q' : Nat → Prop}

theorem below_line (h : ∀ n, Q n ↔ A + n * B ≤ D + n * 0) (n : Nat) : Q n ↔ A ≤ D ∧ (0 < B → n ≤ (D - A) / B) := by
  rw [h]
  by_cases b : 0 < B
  · rw [Nat.le_div_iff_mul_le b]
    constructor
    · intro k; exact ⟨by omega,fun _ => by omega⟩
    · intro ⟨_,k⟩; have := k b; omega
  · have : B = 0 := by omega
    subst this; simp
theorem below_side (c : Prop) (n : Nat) : c ↔ c ∧ (False → n ≤ 0) := by simp
theorem below_and [Decidable T] [Decidable T'] (h : ∀ n, Q n ↔ S ∧ (T → n ≤ R)) (h' : ∀ n, Q' n ↔ S' ∧ (T' → n ≤ R')) (n : Nat) :
    (Q n ∧ Q' n) ↔ (S ∧ S') ∧ (T ∨ T' → n ≤ if T then if T' then if R ≤ R' then R else R' else R else R') := by
  rw [h,h']
  by_cases t : T <;> by_cases t' : T' <;> simp only [t,t',ite_true,ite_false,true_or,or_true,or_self,false_implies,true_implies,and_true]
  · split
    · exact ⟨fun k => ⟨⟨k.1.1,k.2.1⟩,k.1.2⟩,fun k => ⟨⟨k.1.1,k.2⟩,k.1.2,by omega⟩⟩
    · exact ⟨fun k => ⟨⟨k.1.1,k.2.1⟩,k.2.2⟩,fun k => ⟨⟨k.1.1,by omega⟩,k.1.2,k.2⟩⟩
  all_goals (constructor <;> intro k <;> simp_all)

theorem picks_below (h : ∀ n, P n ↔ S ∧ (T → n ≤ R)) (n : Nat) : Choice.greatest.Picks P n ↔ (S ∧ T) ∧ n = R := by
  constructor
  · intro k
    have s := (h n).mp k.1
    by_cases t : T
    · exact ⟨⟨s.1,t⟩,Nat.le_antisymm (s.2 t) (k.2 R ((h R).mpr ⟨s.1,fun _ => Nat.le_refl R⟩))⟩
    · have := k.2 (n+1) ((h _).mpr ⟨s.1,fun x => absurd x t⟩); omega
  · intro ⟨⟨s,t⟩,e⟩
    exact ⟨(h n).mpr ⟨s,fun _ => Nat.le_of_eq e⟩,fun m k => e ▸ ((h m).mp k).2 t⟩
theorem max_below [Decidable S] [Decidable T] (h : ∀ n, P n ↔ S ∧ (T → n ≤ R)) (next : Nat → Flow) :
    choice .greatest P next = if S ∧ T then named R next else .fail .empty := by
  by_cases k : S ∧ T
  · rw [ite_eq_left k]; exact choice_eq ((picks_below h _).mpr ⟨k,rfl⟩)
  · rw [ite_eq_right k]; exact choice_none (fun n x => k ((picks_below h n).mp x).1) (by decide)

theorem above_line (h : ∀ n, Q n ↔ A + n * 0 ≤ D + n * C) (n : Nat) :
    Q n ↔ (¬ A ≤ D → 0 < C) ∧ (if A ≤ D then 0 else 1 + (A - D - 1) / C) ≤ n := by
  rw [h]
  by_cases a : A ≤ D
  · simp [a]; omega
  · by_cases c : 0 < C
    · have : (A - D - 1) / C < n ↔ A - D - 1 < n * C := Nat.div_lt_iff_lt_mul c
      simp only [a,c,ite_false,not_false_eq_true,true_implies,true_and]; omega
    · have : C = 0 := by omega
      subst this; simp [a]
theorem above_side (c : Prop) (n : Nat) : c ↔ c ∧ 0 ≤ n := by simp
theorem above_and (h : ∀ n, Q n ↔ S ∧ L ≤ n) (h' : ∀ n, Q' n ↔ S' ∧ L' ≤ n) (n : Nat) :
    (Q n ∧ Q' n) ↔ (S ∧ S') ∧ (if L ≤ L' then L' else L) ≤ n := by
  rw [h,h']; split
  · exact ⟨fun k => ⟨⟨k.1.1,k.2.1⟩,k.2.2⟩,fun k => ⟨⟨k.1.1,by omega⟩,k.1.2,k.2⟩⟩
  · exact ⟨fun k => ⟨⟨k.1.1,k.2.1⟩,k.1.2⟩,fun k => ⟨⟨k.1.1,k.2⟩,k.1.2,by omega⟩⟩

theorem picks_above (h : ∀ n, P n ↔ S ∧ L ≤ n) (n : Nat) : Choice.least.Picks P n ↔ S ∧ n = L := by
  constructor
  · intro k
    have s := (h n).mp k.1
    exact ⟨s.1,Nat.le_antisymm (k.2 L ((h L).mpr ⟨s.1,Nat.le_refl L⟩)) s.2⟩
  · intro ⟨s,e⟩
    exact ⟨(h n).mpr ⟨s,Nat.le_of_eq e.symm⟩,fun m k => e ▸ ((h m).mp k).2⟩
theorem min_above [Decidable S] (h : ∀ n, P n ↔ S ∧ L ≤ n) (next : Nat → Flow) :
    choice .least P next = if S then named L next else .fail .empty := by
  by_cases k : S
  · rw [ite_eq_left k]; exact choice_eq ((picks_above h _).mpr ⟨k,rfl⟩)
  · rw [ite_eq_right k]; exact choice_none (fun n x => k ((picks_above h n).mp x).1) (by decide)
end

/-! The unknown can stand in a difference `R - n`, as in `c ≤ f * (R - n)`. What is left of `R` is then the unknown of a
linear inequality, and the greatest `n` leaves the least rest. -/

theorem picks_max_rest {Q : Nat → Prop} (h : ∀ m, Q m ↔ A + m * B ≤ D + m * C) (R n : Nat) :
    Choice.greatest.Picks (fun n => n ≤ R ∧ Q (R - n)) n ↔
      (if B < C then A - D ≤ R * (C - B) else A ≤ D) ∧ n = if B < C then (R * (C - B) - (A - D)) / (C - B) else R := by
  by_cases b : B < C
  · rw [ite_eq_left b,ite_eq_left b]
    have pos : 0 < C - B := by omega
    have e (m : Nat) (le : m ≤ R) : Q (R - m) ↔ A - D ≤ R * (C - B) ∧ m * (C - B) ≤ R * (C - B) - (A - D) := by
      have := Nat.mul_le_mul_right (C - B) le
      rw [h,line_up b,Nat.sub_mul]; omega
    by_cases a : A - D ≤ R * (C - B)
    · have f := (picks_max_mul (C - B) (R * (C - B) - (A - D)) _).mpr ⟨by omega,rfl⟩
      have small : (R * (C - B) - (A - D)) / (C - B) ≤ R :=
        Nat.div_le_of_le_mul (by rw [Nat.mul_comm (C - B)]; omega)
      have picks : Choice.greatest.Picks (fun n => n ≤ R ∧ Q (R - n)) ((R * (C - B) - (A - D)) / (C - B)) :=
        ⟨⟨small,(e _ small).mpr ⟨a,f.1⟩⟩,fun m k => f.2 m ((e m k.1).mp k.2).2⟩
      exact ⟨fun k => ⟨a,k.unique picks⟩,fun k => k.2 ▸ picks⟩
    · exact ⟨fun k => absurd ((e n k.1.1).mp k.1.2).1 a,fun k => absurd k.1 a⟩
  · rw [ite_eq_right b,ite_eq_right b]
    by_cases a : A ≤ D
    · have picks : Choice.greatest.Picks (fun n => n ≤ R ∧ Q (R - n)) R :=
        ⟨⟨Nat.le_refl R,(h _).mpr (by rw [Nat.sub_self]; omega)⟩,fun _ k => k.1⟩
      exact ⟨fun k => ⟨a,k.unique picks⟩,fun k => k.2 ▸ picks⟩
    · exact ⟨fun k => absurd ((h _).mp k.1.2) (line_none a b),fun k => absurd k.1 a⟩

/-- What is left of `R` after a quotient that rounds down is a quotient that rounds up. -/
theorem rest_up {E F R : Nat} (less : E < R * F) : R - E / F = 1 + (R * F - E - 1) / F := by
  have pos : 0 < F := Nat.pos_of_ne_zero fun z => by simp [z] at less
  have e := Nat.div_add_mod E F
  have r := Nat.mod_lt E pos
  have q : E / F < R := (Nat.div_lt_iff_lt_mul pos).mpr less
  obtain ⟨k,hk⟩ : ∃ k, R = E / F + 1 + k := ⟨R - (E / F + 1),by omega⟩
  have : R * F - E - 1 = (F - 1 - E % F) + F * k := by
    have : R * F = F * (E / F) + F + F * k := by rw [hk,Nat.mul_comm _ F,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  rw [this,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (show F - 1 - E % F < F by omega)]; omega

theorem picks_min_rest {Q : Nat → Prop} (h : ∀ m, Q m ↔ A + m * B ≤ D + m * C) (R n : Nat) :
    Choice.least.Picks (fun n => n ≤ R ∧ Q (R - n)) n ↔
      (¬ A + R * B ≤ D + R * C → C < B ∧ A ≤ D) ∧
        n = if A + R * B ≤ D + R * C then 0 else 1 + (R * (B - C) - (D - A) - 1) / (B - C) := by
  by_cases all : A + R * B ≤ D + R * C
  · rw [ite_eq_left all]
    have picks : Choice.least.Picks (fun n => n ≤ R ∧ Q (R - n)) 0 := ⟨⟨Nat.zero_le R,(h _).mpr all⟩,fun _ _ => Nat.zero_le _⟩
    exact ⟨fun k => ⟨fun x => absurd all x,k.unique picks⟩,fun k => k.2 ▸ picks⟩
  · rw [ite_eq_right all]
    by_cases b : C < B ∧ A ≤ D
    · have over : D - A < R * (B - C) := by
        have := Nat.mul_le_mul_left R (Nat.le_of_lt b.1)
        rw [Nat.mul_sub]; omega
      rw [← rest_up over]
      have f := (picks_max_line h ((D - A) / (B - C))).mpr ⟨b,rfl⟩
      have less : (D - A) / (B - C) < R := by
        refine Nat.lt_of_not_le fun le => all ?_
        have one := (h _).mp f.1
        have := Nat.mul_le_mul_right (B - C) le
        rw [Nat.mul_sub,Nat.mul_sub] at this
        have := Nat.mul_le_mul_left R (Nat.le_of_lt b.1)
        have := Nat.mul_le_mul_left ((D - A) / (B - C)) (Nat.le_of_lt b.1)
        omega
      have picks : Choice.least.Picks (fun n => n ≤ R ∧ Q (R - n)) (R - (D - A) / (B - C)) :=
        ⟨⟨Nat.sub_le _ _,by rw [Nat.sub_sub_self (Nat.le_of_lt less)]; exact f.1⟩,fun m k => by
          have := f.2 _ k.2; have := k.1; omega⟩
      exact ⟨fun k => ⟨fun _ => b,k.unique picks⟩,fun k => k.2 ▸ picks⟩
    · refine ⟨fun k => absurd ((h _).mp k.1.2) fun le => ?_,fun k => absurd (k.1 all) b⟩
      by_cases c : C < B
      · have := Nat.mul_le_mul_left (R - n) (Nat.le_of_lt c); omega
      · have c := Nat.le_of_not_lt c
        have := Nat.mul_le_mul_right (C - B) (Nat.sub_le R n)
        rw [Nat.mul_sub,Nat.mul_sub] at this
        have := Nat.mul_le_mul_left R c
        have := Nat.mul_le_mul_left (R - n) c
        omega

theorem max_rest {Q : Nat → Prop} (h : ∀ m, Q m ↔ A + m * B ≤ D + m * C) (R : Nat) (next : Nat → Flow) :
    choice .greatest (fun n => n ≤ R ∧ Q (R - n)) next = if (if B < C then A - D ≤ R * (C - B) else A ≤ D) then
      named (if B < C then (R * (C - B) - (A - D)) / (C - B) else R) next else .fail .empty := by
  by_cases k : (if B < C then A - D ≤ R * (C - B) else A ≤ D)
  · rw [ite_eq_left k]; exact choice_eq ((picks_max_rest h R _).mpr ⟨k,rfl⟩)
  · rw [ite_eq_right k]; exact choice_none (fun n x => k ((picks_max_rest h R n).mp x).1) (by decide)

theorem min_rest {Q : Nat → Prop} (h : ∀ m, Q m ↔ A + m * B ≤ D + m * C) (R : Nat) (next : Nat → Flow) :
    choice .least (fun n => n ≤ R ∧ Q (R - n)) next = if ¬ A + R * B ≤ D + R * C → C < B ∧ A ≤ D then
      named (if A + R * B ≤ D + R * C then 0 else 1 + (R * (B - C) - (D - A) - 1) / (B - C)) next else .fail .empty := by
  by_cases k : (¬ A + R * B ≤ D + R * C → C < B ∧ A ≤ D)
  · rw [ite_eq_left k]; exact choice_eq ((picks_min_rest h R _).mpr ⟨k,rfl⟩)
  · rw [ite_eq_right k]; exact choice_none (fun n x => k ((picks_min_rest h R n).mp x).1) (by decide)

/-! A difference in the condition adds that it is not below zero, and this says nothing about the unknown. -/

theorem picks_side {c : Prop} {Q : Nat → Prop} (kind : Choice) (h : ∀ n, P n ↔ c ∧ Q n) (n : Nat) :
    kind.Picks P n ↔ c ∧ kind.Picks Q n := by
  have same (k : c) : P = Q := funext fun m => propext ((h m).trans ⟨And.right,fun q => ⟨k,q⟩⟩)
  constructor
  · intro p
    have k : c := by cases kind <;> exact ((h n).mp p.1).1
    exact ⟨k,same k ▸ p⟩
  · intro ⟨k,q⟩; exact (same k).symm ▸ q

theorem choice_side {c : Prop} [Decidable c] {Q : Nat → Prop} (kind : Choice) (one : kind ≠ .only) (h : ∀ n, P n ↔ c ∧ Q n)
    (next : Nat → Flow) : choice kind P next = if c then choice kind Q next else .fail .empty := by
  split
  · next k => rw [show P = Q from funext fun m => propext ((h m).trans ⟨And.right,fun q => ⟨k,q⟩⟩)]
  · next k => exact choice_none (fun n x => k ((picks_side kind h n).mp x).1) one

namespace Line
open Lean Meta

/-- A sum without zeros, with the proof that it is `a + b`. -/
def sum (a b : Lean.Expr) : Lean.Expr × Option Lean.Expr :=
  if a == mkNatLit 0 then (b,some (mkApp (mkConst ``Nat.zero_add) b))
  else if b == mkNatLit 0 then (a,some (mkApp (mkConst ``Nat.add_zero) a))
  else (mkNatAdd a b,none)

/-- A product without zeros and ones, with the proof that it is `a * b`. -/
def product (a b : Lean.Expr) : Lean.Expr × Option Lean.Expr :=
  if a == mkNatLit 0 then (a,some (mkApp (mkConst ``Nat.zero_mul) b))
  else if b == mkNatLit 0 then (b,some (mkApp (mkConst ``Nat.mul_zero) a))
  else if a == mkNatLit 1 then (b,some (mkApp (mkConst ``Nat.one_mul) b))
  else if b == mkNatLit 1 then (a,some (mkApp (mkConst ``Nat.mul_one) a))
  else (mkNatMul a b,none)

/-- A number `e = A + n * B` with its parts and the proof. -/
structure Split where
  e : Lean.Expr
  A : Lean.Expr
  B : Lean.Expr
  proof : Lean.Expr

/-- `s` with shorter parts. -/
def Split.tidy (s : Split) (n : Lean.Expr) (A B : Lean.Expr × Option Lean.Expr) : MetaM Split := do
  if A.2.isNone && B.2.isNone then return s
  let part (old : Lean.Expr) (new : Lean.Expr × Option Lean.Expr) : MetaM Lean.Expr :=
    match new.2 with | some h => pure h | none => mkEqRefl old
  return {s with
    A := A.1, B := B.1
    proof := mkAppN (mkConst ``line_eq) #[s.A,s.B,s.e,n,A.1,B.1,s.proof,← part s.A A,← part s.B B]}

/-- `e` as `A + n * B`, if `n` stands at most once in each product. The proof has all its arguments: the
numbers can be words of the calldata, and a unifier that compares them with a literal would unfold them. -/
partial def split (n e : Lean.Expr) : MetaM (Option Split) := do
  let zero := mkNatLit 0
  unless n.occurs e do return some ⟨e,e,zero,mkApp2 (mkConst ``line_const) e n⟩
  if e == n then return some ⟨e,zero,mkNatLit 1,mkApp (mkConst ``line_var) n⟩
  let #[_,_,_,_,a,b] := e.getAppArgs | return none
  if e.isAppOf ``HAdd.hAdd then
    let (some x,some y) := (← split n a,← split n b) | return none
    let s : Split := ⟨e,mkNatAdd x.A y.A,mkNatAdd x.B y.B,
      mkAppN (mkConst ``line_add) #[x.A,x.B,y.A,y.B,a,b,n,x.proof,y.proof]⟩
    return some (← s.tidy n (sum x.A y.A) (sum x.B y.B))
  if e.isAppOf ``HMul.hMul then
    if !n.occurs b then
      let some x ← split n a | return none
      let s : Split := ⟨e,mkNatMul x.A b,mkNatMul x.B b,mkAppN (mkConst ``line_mul) #[x.A,x.B,a,n,b,x.proof]⟩
      return some (← s.tidy n (product x.A b) (product x.B b))
    if !n.occurs a then
      let some x ← split n b | return none
      let s : Split := ⟨e,mkNatMul a x.A,mkNatMul a x.B,mkAppN (mkConst ``line_mul') #[x.A,x.B,b,n,a,x.proof]⟩
      return some (← s.tidy n (product a x.A) (product a x.B))
  return none

/-- `A`, `B`, `C`, `D` and the proof of `∀ n, P n ↔ A + n * B ≤ D + n * C`. -/
def line? (P : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let p := (P.beta #[n]).headBeta
    let (l,r) ← match p.getAppFnArgs with
      | (``LE.le,#[.const ``Nat [],_,l,r]) => pure (l,r)
      | (``GE.ge,#[.const ``Nat [],_,r,l]) => pure (l,r)
      | (``LT.lt,#[.const ``Nat [],_,l,r]) => pure (mkNatAdd l (mkNatLit 1),r)
      | (``GT.gt,#[.const ``Nat [],_,r,l]) => pure (mkNatAdd l (mkNatLit 1),r)
      | _ => return none
    let (some x,some y) := (← split n l,← split n r) | return none
    let form := mkNatLE (mkNatAdd x.A (mkNatMul n x.B)) (mkNatAdd y.A (mkNatMul n y.B))
    let h := mkAppN (mkConst ``line_le) #[x.A,x.B,y.B,y.A,l,r,n,x.proof,y.proof]
    return some #[x.A,x.B,y.B,y.A,← mkLambdaFVars #[n] (← mkExpectedTypeHint h (mkIff p form))]

/-- `c`, `Q` and the proof of `∀ n, P n ↔ c ∧ Q n`, where `c` does not speak about the unknown. -/
def side? (P : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let p := (P.beta #[n]).headBeta
    let .app (.app (.const ``And _) a) b := p | return none
    if !n.occurs a then return some (a,← mkLambdaFVars #[n] b,← mkLambdaFVars #[n] (mkApp (mkConst ``Iff.refl) p))
    if !n.occurs b then return some (b,← mkLambdaFVars #[n] a,← mkLambdaFVars #[n] (mkApp2 (mkConst ``and_comm) a b))
    return none

private def le? (c : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  match c.getAppFnArgs with
  | (``LE.le,#[.const ``Nat [],_,x,y]) => some (x,y)
  | (``GE.ge,#[.const ``Nat [],_,y,x]) => some (x,y)
  | _ => none

/-- The parts of a conjunction, with a proof of each from a proof of the whole. -/
partial def conjuncts (p h : Lean.Expr) : List (Lean.Expr × Lean.Expr) :=
  match p with
  | .app (.app (.const ``And _) a) b =>
    conjuncts a (mkApp3 (mkConst ``And.left) a b h) ++ conjuncts b (mkApp3 (mkConst ``And.right) a b h)
  | _ => [(p,h)]

/-- A conjunction from proofs of its parts. -/
partial def conjoin (known : List (Lean.Expr × Lean.Expr)) (p : Lean.Expr) : Option Lean.Expr :=
  match p with
  | .app (.app (.const ``And _) a) b => return mkApp4 (mkConst ``And.intro) a b (← conjoin known a) (← conjoin known b)
  | _ => known.lookup p

/-- `R`, `Q` and the proof of `∀ n, P n ↔ n ≤ R ∧ Q (R - n)`, if the unknown stands only in this difference. -/
def rest? (P : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let p := (P.beta #[n]).headBeta
    let parts := (conjuncts p (.bvar 0)).map (·.1)
    let some limit := parts.find? fun c => (le? c).any fun (x,y) => x == n && !n.occurs y | return none
    let some (_,R) := le? limit | return none
    let [q] := (parts.filter (· != limit)).eraseDups | return none
    let left := mkNatSub R n
    let Q ← withLocalDeclD `m (mkConst ``Nat) fun m => mkLambdaFVars #[m] (q.replace fun t => if t == left then some m else none)
    if n.occurs Q then return none
    let r := mkAnd limit q
    let there ← withLocalDeclD `h p fun h => do
      let known := conjuncts p h
      let (some a,some b) := (known.lookup limit,known.lookup q) | return none
      return some (← mkLambdaFVars #[h] (mkApp4 (mkConst ``And.intro) limit q a b))
    let back ← withLocalDeclD `h r fun h => do
      let some k := conjoin (conjuncts r h) p | return none
      return some (← mkLambdaFVars #[h] k)
    let (some there,some back) := (there,back) | return none
    return some (R,Q,← mkLambdaFVars #[n] (mkApp4 (mkConst ``Iff.intro) p r there back))

/-- `∀ n, P n ↔ S ∧ (T → n ≤ R)`, or `∀ n, P n ↔ S ∧ L ≤ n` for a least number, if all parts of `P` limit the unknown on
this side or do not speak about it. Counts the parts that do. -/
partial def limits? (least : Bool) (P : Lean.Expr) : MetaM (Option (Nat × Lean.Expr)) := do
  let zero (e : Lean.Expr) := do return (← whnfR e).nat? == some 0 || (← whnfR e).rawNatLit? == some 0
  if let some #[_,B,C,_,h] ← line? P then
    if ← zero C <&> (!least && ·) then return some (1,← mkAppM ``below_line #[h])
    if ← zero B <&> (least && ·) then return some (1,← mkAppM ``above_line #[h])
  let found ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let p := (P.beta #[n]).headBeta
    if !n.occurs p then return some (Sum.inl p)
    let .app (.app (.const ``And _) a) b := p | return none
    return some (Sum.inr (← mkLambdaFVars #[n] a,← mkLambdaFVars #[n] b))
  match found with
  | none => return none
  | some (.inl c) => return some (0,mkApp (mkConst (if least then ``above_side else ``below_side)) c)
  | some (.inr (a,b)) =>
    let some (k,h) ← limits? least a | return none
    let some (l,h') ← limits? least b | return none
    return some (k+l,← mkAppM (if least then ``above_and else ``below_and) #[h,h'])

/-- Whether an inequality is left without such conditions. -/
partial def lined (least : Bool) (P : Lean.Expr) : MetaM Bool := do
  if (← line? P).isSome then return true
  if let some (_,Q,_) ← rest? P then if (← line? Q).isSome then return true
  if (← limits? least P).any (·.1 > 1) then return true
  let some (_,Q,_) ← side? P | return false
  lined least Q

/-- Rewrites with `rule`, the theorem about the least or the greatest solution. -/
def solve (kind P : Lean.Expr) (least greatest : Name) (last : Lean.Expr) : SimpM Simp.Step := do
  let some rule := if kind.isConstOf ``Choice.least then some least
    else if kind.isConstOf ``Choice.greatest then some greatest else none | return .continue
  let P ← instantiateMVars P
  let some #[A,B,C,D,h] ← line? P | do
    if let some (R,Q,same) ← rest? P then
      if let some #[A,B,C,D,h] ← line? Q then
        -- `P` is this conjunction, and the rule speaks about the conjunction
        let P' ← withLocalDeclD `n (mkConst ``Nat) fun n => do
          mkLambdaFVars #[n] (mkAnd (mkNatLE n R) (Q.beta #[mkNatSub R n]))
        let eq ← mkAppM ``funext #[← withLocalDeclD `n (mkConst ``Nat) fun n => do
          let iff ← mkExpectedTypeHint (same.beta #[n]) (mkIff (P.beta #[n]) (P'.beta #[n]))
          mkLambdaFVars #[n] (← mkPropExt iff)]
        let flow := rule == ``min_line || rule == ``max_line
        let least := kind.isConstOf ``Choice.least
        let name := match flow,least with
          | true,true => ``min_rest | true,false => ``max_rest
          | false,true => ``picks_min_rest | false,false => ``picks_max_rest
        let pf := mkAppN (mkConst name) #[A,B,C,D,Q,h,R,last]
        let to ← instantiateMVars (← inferType pf)
        let head := if flow then ``choice else ``Choice.Picks
        let first ← mkCongrArg (← withLocalDeclD `P (← inferType P) fun X => do
          mkLambdaFVars #[X] (mkAppN (mkConst head) #[kind,X,last])) eq
        if let some (_,_,e) := to.eq? then
          return .visit {expr := e, proof? := some (← mkEqTrans first pf)}
        let some (_,e) := to.iff? | return .continue
        return .visit {expr := e, proof? := some (← mkEqTrans first (← mkPropExt pf))}
    let least := kind.isConstOf ``Choice.least
    if let some (k,h) ← limits? least P then
      if k > 1 then
        let flow := rule == ``min_line || rule == ``max_line
        let P' ← withLocalDeclD `n (mkConst ``Nat) fun n => do
          mkLambdaFVars #[n] (← whnfR (← inferType (mkApp h n))).appFn!.appArg!
        let name := match flow,least with
          | true,true => ``min_above | true,false => ``max_below
          | false,true => ``picks_above | false,false => ``picks_below
        let pf ← mkAppM name #[h,last]
        let to ← instantiateMVars (← inferType pf)
        let whole := mkAppN (mkConst (if flow then ``choice else ``Choice.Picks)) #[kind,P,last]
        unless ← isDefEq P P' do return .continue
        if let some (_,_,e) := to.eq? then
          return .visit {expr := e, proof? := some (← mkExpectedTypeHint pf (← mkEq whole e))}
        let some (_,e) := to.iff? | return .continue
        return .visit {expr := e, proof? := some (← mkExpectedTypeHint (← mkPropExt pf) (← mkEq whole e))}
    let some (c,Q,h) ← side? P | return .continue
    unless ← lined (kind.isConstOf ``Choice.least) Q do return .continue
    let proof ← if rule == ``min_line || rule == ``max_line then
        mkAppOptM ``choice_side #[P,c,none,Q,kind,← mkDecideProof (← mkAppM ``Ne #[kind,mkConst ``Choice.only]),h,last]
      else mkPropExt (mkAppN (mkConst ``picks_side) #[P,c,Q,kind,h,last])
    let some (_,_,e) := (← instantiateMVars (← inferType proof)).eq? | return .continue
    return .visit {expr := e, proof? := some proof}
  let proof := mkAppN (mkConst rule) #[A,B,C,D,P,h,last]
  let type ← instantiateMVars (← inferType proof)
  if let some (_,_,e) := type.eq? then return .visit {expr := e, proof? := some proof}
  let some (_,e) := type.iff? | return .continue
  return .visit {expr := e, proof? := some (← mkPropExt proof)}
end Line

open Lean Meta in
simproc_decl line_choice (choice _ _ _) := fun e => do
  let #[kind,P,next] := e.getAppArgs | return .continue
  Line.solve kind P ``min_line ``max_line next

open Lean Meta in
simproc_decl line_picks (Choice.Picks _ _ _) := fun e => do
  let #[kind,P,n] := e.getAppArgs | return .continue
  Line.solve kind P ``picks_min_line ``picks_max_line n

example (x y b : Nat) (next : Nat → Flow) (hx : 0 < x) (hb : 0 < b) (h : 997 * b < 997 * y) :
    choice .least (fun n => b * (1000 * x + 997 * n) ≤ 997 * n * y) next =
      named (1 + (b * (1000 * x) - 1) / (997 * y - b * 997)) next := by
  have : b * (1000 * x) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp only [line_choice]
  simp_all [Nat.mul_comm b 997]

-- the most that an exchange can pay, and the least that has to go
example (f c R : Nat) (next : Nat → Flow) (pos : 0 < f) (fits : c ≤ R * f) :
    choice .greatest (fun n => n ≤ R ∧ f * (R - n) ≥ c) next = named ((R * f - c) / f) next := by
  simp only [line_choice]
  simp_all
example (f c R : Nat) (next : Nat → Flow) (less : c < R * f) :
    choice .least (fun n => (n ≤ R ∧ n ≤ R) ∧ (R - n) * f ≤ c) next = named (1 + (R * f - c - 1) / f) next := by
  simp only [line_choice]
  have pos : 0 < f := Nat.pos_of_ne_zero fun z => by simp [z] at less
  simp [pos,Nat.not_le_of_lt less]
-- two limits for one number, of which one can be absent
example (b x y : Nat) (next : Nat → Flow) (pos : 0 < b) :
    choice .greatest (fun n => n * 0 ≤ x ∧ n * b ≤ y) next = named (y / b) next := by
  simp only [line_choice]
  simp [pos]
example (a b x y : Nat) (next : Nat → Flow) (ha : 0 < a) (hb : 0 < b) (less : y / b ≤ x / a) :
    choice .greatest (fun n => n * a ≤ x ∧ n * b ≤ y) next = named (y / b) next := by
  simp only [line_choice]
  simp [ha,hb]; congr 1; split <;> omega
example (x y : Nat) (next : Nat → Flow) (less : x ≤ y) :
    choice .least (fun n => x ≤ n ∧ y ≤ n) next = named y next := by
  simp only [line_choice]
  simp; congr 1; repeat' split
  all_goals omega
-- the unknown of a share that rounds up, behind the difference of two results
example (x a b : Nat) (next : Nat → Flow) (h : b ≤ a) (pos : 0 < x * (a - b)) (less : 0 < a) :
    choice .least (fun n => b ≤ a ∧ x * (a - b) ≤ n * a) next = named (1 + (x * (a - b) - 1) / a) next := by
  simp only [line_choice]
  have : x * (a - b) ≠ 0 := by omega
  simp_all
example (x a b c : Nat) (next : Nat → Flow) (h : ¬ b ≤ a) :
    choice .greatest (fun n => (n * c ≤ x * (a - b) ∧ b ≤ a) ∧ 1 ≤ x) next = .fail .empty := by
  simp only [line_choice]
  simp [h]
end Spec
end Hence.Core
