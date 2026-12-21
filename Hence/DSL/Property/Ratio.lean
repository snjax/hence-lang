import Hence.DSL.Property

namespace Hence.DSL.Property.Ratio

/-- Compare ratios by cross multiplication. A zero denominator is terminal:
    a positive denominator cannot reappear later in the history. This permits
    redeeming the last unit, without silently identifying 0/0 with a price. -/
def Safe (a s b t : Nat) : Prop := (s = 0 → t = 0) ∧ a * t ≤ b * s

theorem upper {x d : Nat} (hd : 0 < d) : x ≤ ((x + d - 1) / d) * d := by
  have h := Nat.lt_mul_div_succ (x + d - 1) hd
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d] at h
  omega

theorem mint {a s b t n q : Nat}
    (x : b = a + q) (y : t = s + n) (h : 0 < s) (price : n * a ≤ q * s) : Safe a s b t := by
  refine ⟨by omega, ?_⟩
  rw [x,y,Nat.add_mul,Nat.mul_add,Nat.mul_comm a n]
  omega

theorem burn {a s b t n q : Nat}
    (x : b + q = a) (y : t + n = s) (price : q * s ≤ n * a) : Safe a s b t := by
  refine ⟨by omega, ?_⟩
  rw [← x,← y,Nat.mul_add,Nat.mul_add,Nat.mul_comm n q] at price
  rw [← x,← y,Nat.add_mul,Nat.mul_add,Nat.mul_comm b n]
  omega

theorem trans {a s b t c u : Nat} (x : Safe a s b t) (y : Safe b t c u) : Safe a s c u := by
  refine ⟨fun h => y.1 (x.1 h),?_⟩
  by_cases empty : t = 0
  · simp [y.1 empty]
  have h := Nat.mul_le_mul_right u x.2
  have j := Nat.mul_le_mul_right s y.2
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero empty)
  simp only [Nat.mul_left_comm, Nat.mul_comm] at h j ⊢
  omega

def Holds (asset shares : String) (a b : State) : Prop :=
  Safe (a (.scalar asset)) (a (.scalar shares)) (b (.scalar asset)) (b (.scalar shares))

def Claim (raw : List Nat) (asset shares : String) : Prop :=
  ∃ p, Source.Translation raw p ∧ asset ≠ shares ∧ asset ∈ p.contract.scalars ∧
    shares ∈ p.contract.scalars ∧ ∀ a b, History p.contract a b → Holds asset shares a b

theorem refl (a s : Nat) : Safe a s a s := ⟨id, Nat.le_refl _⟩

theorem prove {raw : List Nat} {p : Source.Program} {x y : String}
    (source : Source.Translation raw p)
    (fields : x ≠ y ∧ x ∈ p.contract.scalars ∧ y ∈ p.contract.scalars)
    (methods : ∀ m ∈ p.contract.methods, StepCheck p.contract (Holds x y) m) :
    Claim raw x y :=
  ⟨p, source, fields.1, fields.2.1, fields.2.2,
    history_sound (fun _ => refl _ _) (fun h k => trans h k) methods⟩

theorem Claim.resolve {raw : List Nat} {p : Source.Program} {x y : String}
    (claim : Claim raw x y) (source : Source.Translation raw p) :
    ∀ a b, History p.contract a b → Holds x y a b := by
  obtain ⟨q, hq, _, _, _, holds⟩ := claim
  obtain rfl := source.unique hq
  exact holds

theorem positive {d : String} (c : Context) {e : Expr}
    (ok : (Expr.eval (.div e (.scalar d)) {c with responses := []}).isSome = true) :
    0 < c.read (.scalar d) := by
  by_cases h : c.read (.scalar d) = 0
  · cases he : e.eval {c with responses := []} <;>
      simp [Expr.eval, bind, Option.bind, he, h] at ok
  · exact Nat.pos_of_ne_zero h

end Hence.DSL.Property.Ratio
