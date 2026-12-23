import Hence.Core.Math.Newton

/-! Solver theorems in the form of loop contracts. -/
namespace Hence.Core.Math
open Poly

namespace Newton

/-- What the form of a constraint must satisfy. `convex_shape` checks it. -/
structure Shape (f : Convex) (k K W : Nat) : Prop where
  zero : eval f.p 0 ≤ f.c
  degree : 1 ≤ k ∧ f.p.length ≤ k+1
  order : f.order k ≤ K
  precision : 0 < W

/-- Premises for solving `max ? { p x ≤ m*x + c }` from above, checked once per loop. The start is
    an upper bound within the factor `R` of the first infeasible point. -/
structure Ready (f : Convex) (k K W R bits N x0 : Nat) : Prop extends Shape f k K W where
  top : ∀ z, f.Below z → z ≤ x0
  ratio : x0 ≤ R*(f.root x0 + 1)
  size : x0 < 2^bits
  count : covers k K W R bits N = true

/-- Bound on the remaining rounds from the state `x`. -/
def rank (f : Convex) (k K W x0 x : Nat) : Nat :=
  if f.Below x then 0 else
    steps (shrink k K W (2^(f.root x0 + 1).log2)) (x - (f.root x0 + 1)) + 1

variable {f : Convex} {k K W R bits N x0 x d : Nat}

theorem root_isMax (zero : eval f.p 0 ≤ f.c) (top : ∀ z, f.Below z → z ≤ x0) :
    IsMax f.Below (f.root x0) :=
  largest_isMax (by simpa [Convex.Below] using zero) top

/-- One round, as a verification condition sees it. -/
theorem body (h : Shape f k K W) (top : ∀ z, f.Below z → z ≤ x0) (low : f.root x0 ≤ x) (high : x ≤ x0)
    (out : ¬ f.Below x) (good : f.Good W x d) :
    f.root x0 ≤ x-d ∧ x-d ≤ x0 ∧ rank f k K W x0 (x-d) < rank f k K W x0 x := by
  have max := root_isMax h.zero top
  unfold rank
  generalize f.root x0 = t at *
  have ne : t ≠ x := fun e => out (e ▸ max.1)
  have next : t ≤ x-d := by
    have safe := good.safe
    have r := Convex.reach h.zero out max.1
    have : (t+(d-1))*f.slope x < x*f.slope x := by rw [Nat.add_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  refine ⟨next,by omega,?_⟩
  rw [ite_eq_right out]
  split
  · exact Nat.succ_pos _
  next out' =>
    have ne' : t ≠ x-d := fun e => out' (e ▸ max.1)
    have hd := good.pos
    have stop : ¬ f.Below (t+1) := fun b => by have := max.2 _ b; omega
    have low : 2^(t+1).log2 ≤ t+1 := Nat.log2_self_le (by omega)
    have split : x = t+1 + (x-(t+1)) := by omega
    rw [split] at good
    have r := Convex.round h.order h.degree.1 h.degree.2 h.zero h.precision stop (Nat.two_pow_pos _) low good
    have pos : x-(t+1) ≠ 0 := by omega
    rw [steps_pos pos (shrink_cap _ _ _ _ _)]
    refine Nat.succ_lt_succ (Nat.lt_succ_of_le (steps_mono ?_ (shrink_cap _ _ _ _) ?_))
    · exact shrink_mono (by have := h.degree.1; omega) h.precision (Nat.two_pow_pos _)
    · rw [show x-d-(t+1) = x-(t+1)-d by omega]; exact r

/-- At most `N+1` rounds from the start. -/
theorem rank_start (h : Ready f k K W R bits N x0) : rank f k K W x0 x0 ≤ N+1 := by
  have max := root_isMax h.zero h.top
  unfold rank
  split
  · exact Nat.zero_le _
  next out =>
    have ratio := h.ratio
    have size := h.size
    have le := h.top _ max.1
    generalize f.root x0 = t at *
    have ne : t ≠ x0 := fun e => out (e ▸ max.1)
    exact Nat.succ_le_succ
      (covers_steps (by have := h.degree.1; omega) h.precision (Nat.succ_pos t) h.count
        (by omega) size ratio)

/-- The relation established by the loop body. -/
def Round (f : Convex) (W x x' : Nat) : Prop := ∃ d, f.Good W x d ∧ x' = x-d

/-- `while p x > m*x + c do x := x - d`, for any property of the exact maximum. -/
def loop (h : Ready f k K W R bits N x0) (post : Nat → Prop)
    (use : ∀ x, IsMax f.Below x → post x) : Loop f.Below (Round f W) post x0 (N+1) where
  inv x := f.root x0 ≤ x ∧ x ≤ x0
  rank := rank f k K W x0
  init := ⟨h.top _ (root_isMax h.zero h.top).1,Nat.le_refl _⟩
  bound := rank_start h
  keep _ _ i out step := by
    obtain ⟨d,good,rfl⟩ := step
    have b := body h.toShape h.top i.1 i.2 out good
    exact ⟨b.1,b.2.1⟩
  drop _ _ i out step := by
    obtain ⟨d,good,rfl⟩ := step
    exact (body h.toShape h.top i.1 i.2 out good).2.2
  exit x i done := use x ⟨done,fun z b => Nat.le_trans ((root_isMax h.zero h.top).2 z b) i.1⟩

/-- Every point outside the constraint is a valid start. -/
theorem top_of_above (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x0) : ∀ z, f.Below z → z ≤ x0 := by
  intro z b
  apply Classical.byContradiction
  intro h
  exact out (Convex.below_down zero x0 z (by omega) b)

/-- `max ? P` by `while ¬ P x do x := x-d`. The witness `y` is any feasible point near the
    start, such as `x0/2`, the last feasible power of two, or zero with a large `R`. -/
def maximum {P : Nat → Prop} {y : Nat} (form : ∀ x, P x ↔ f.Below x) (shape : Shape f k K W)
    (top : ∀ z, P z → z ≤ x0) (near : P y ∧ x0 ≤ R*(y+1)) (size : x0 < 2^bits)
    (count : covers k K W R bits N = true) : Loop P (Round f W) (IsMax P) x0 (N+1) :=
  have top : ∀ z, f.Below z → z ≤ x0 := fun z b => top z ((form z).mpr b)
  have le := (root_isMax shape.zero top).2 y ((form y).mp near.1)
  let l := loop ⟨shape,top,Nat.le_trans near.2 (Nat.mul_le_mul_left R (Nat.succ_le_succ le)),size,count⟩
    (IsMax P) fun _ m => m.congr fun x => (form x).symm
  { inv := l.inv, rank := l.rank, init := l.init, bound := l.bound
    keep := fun s s' i d => l.keep s s' i (mt (form s).mpr d)
    drop := fun s s' i d => l.drop s s' i (mt (form s).mpr d)
    exit := fun s i d => l.exit s i ((form s).mp d) }

/-- `min ? P` by `while P x do x := x-d`. The answer is `x+1`. The witness `y` is a point outside
    `P` near the start. -/
def minimum {P : Nat → Prop} {y : Nat} (form : ∀ x, ¬ P x ↔ f.Below x) (shape : Shape f k K W)
    (start : P x0) (near : ¬ P y ∧ x0 ≤ R*(y+1)) (size : x0 < 2^bits)
    (count : covers k K W R bits N = true) :
    Loop (fun x => ¬ P x) (Round f W) (fun x => IsMin P (x+1)) x0 (N+1) :=
  have top := top_of_above shape.zero fun b => (form x0).mpr b start
  let l := maximum (P := fun x => ¬ P x) form shape (fun z p => top z ((form z).mp p)) near size count
  { l with
    exit := fun s i d => ((l.exit s i d).isMin fun a b le p => (form a).mpr
      (Convex.below_down shape.zero a b le ((form b).mp p))).congr fun _ => Classical.not_not }

/-- One failed test at `b` puts every answer above `b`. A result that must not exceed `b` then
    needs no search. -/
theorem beyond {P : Nat → Prop} {b : Nat} (form : ∀ x, ¬ P x ↔ f.Below x)
    (zero : eval f.p 0 ≤ f.c) (fail : ¬ P b) : ∀ y, P y → b < y := by
  intro y p
  apply Classical.byContradiction
  intro le
  exact (form y).mpr (Convex.below_down zero y b (by omega) ((form b).mp fail)) p

/-- Quotients of scaled operands. `G'` rounds the excess down, `M'` rounds the slope up. -/
theorem quotient_of {G' M' S : Nat} (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x)
    (lower : G'*S ≤ f.gap x) (upper : f.gap x < (G'+1)*S)
    (over : f.slope x ≤ M'*S) (close : M'*S*W ≤ f.slope x*(W+1)) :
    f.Good W x (max 1 (G'/M')) := by
  have pos := Convex.slope_pos zero out
  have hS : 0 < S := Nat.pos_of_ne_zero fun z => by subst z; omega
  have hM : 0 < M' := Nat.pos_of_ne_zero fun z => by subst z; omega
  have q1 := Nat.div_mul_le_self G' M'
  have q2 := Nat.lt_mul_div_succ G' hM
  generalize hq : G'/M' = q at *
  refine ⟨Nat.le_max_left _ _,?_,?_⟩
  · by_cases small : q ≤ 1
    · rw [Nat.max_eq_left small,Nat.sub_self,Nat.zero_mul]
      exact Convex.gap_pos out
    · rw [Nat.max_eq_right (by omega)]
      refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show q-1 < q by omega) pos) ?_
      have a := Nat.mul_le_mul_left q over
      have b := Nat.mul_le_mul_right S q1
      grind
  · have a := Nat.mul_le_mul_right S (Nat.succ_le_of_lt q2)
    have b := Nat.mul_le_mul_right W (Nat.le_trans (Nat.le_of_lt upper) a)
    have c := Nat.mul_le_mul_left (q+1) close
    have e : q+1 ≤ max 1 q + 1 := Nat.succ_le_succ (Nat.le_max_right _ _)
    have e := Nat.mul_le_mul_right (f.slope x * (W+1)) e
    grind

/-- Truncation of both operands by `s` bits. -/
theorem quotient {s : Nat} (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x)
    (large : W ≤ f.slope x / 2^s) :
    f.Good W x (max 1 (f.gap x / 2^s / (f.slope x / 2^s + 1))) := by
  have hS := Nat.two_pow_pos s
  have g1 := Nat.div_mul_le_self (f.gap x) (2^s)
  have g2 := Nat.lt_mul_div_succ (f.gap x) hS
  have m1 := Nat.div_mul_le_self (f.slope x) (2^s)
  have m2 := Nat.lt_mul_div_succ (f.slope x) hS
  have w := Nat.mul_le_mul_right (2^s) large
  refine quotient_of zero out g1 (by rw [Nat.mul_comm]; exact g2)
    (by rw [Nat.mul_comm]; exact Nat.le_of_lt m2) ?_
  have a := Nat.mul_le_mul_right W m1
  grind

/-- The exact quotient has every precision. -/
theorem quotient_exact (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x) :
    f.Good W x (max 1 (f.gap x / f.slope x)) :=
  quotient_of (S := 1) zero out (by omega) (by omega) (by omega)
    (by rw [Nat.mul_one]; exact Nat.mul_le_mul_left _ (Nat.le_succ W))

/-- The classical update `⌊(x*slope - gap)/slope⌋`, with any formula `v` for its value. -/
theorem classical {v : Nat} (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x)
    (low : v*f.slope x + f.gap x ≤ x*f.slope x) (high : x*f.slope x < (v+1)*f.slope x + f.gap x) :
    f.Good W x (x-v) := by
  have pos := Convex.slope_pos zero out
  have gap := Convex.gap_pos out
  generalize hM : f.slope x = M at *
  generalize hG : f.gap x = G at *
  have lt : v < x := Nat.lt_of_mul_lt_mul_right (a := M) (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [show v+r+1-v = r+1 by omega]
  refine ⟨by omega,?_,?_⟩
  · rw [hM,hG,Nat.add_sub_cancel]; grind
  · rw [hM,hG]
    have a : G*W ≤ (r+1)*M*W := Nat.mul_le_mul_right W (by grind)
    have b : 0 ≤ M*W + (r+2)*M := Nat.zero_le _
    grind

/-- Largest intermediate values occur at the start. -/
theorem sizes (le : x ≤ x0) : eval f.p x ≤ eval f.p x0 ∧ deriv f.p x ≤ deriv f.p x0 ∧
    f.gap x ≤ eval f.p x0 ∧ f.slope x ≤ deriv f.p x0 := by
  have a := eval_mono f.p le
  have b := deriv_mono f.p le
  exact ⟨a,b,Nat.le_trans (Nat.sub_le _ _) a,Nat.le_trans (Nat.sub_le _ _) b⟩

end Newton
end Hence.Core.Math
