/-! Extremal choices and the loop contract shared by all solver theorems. -/
namespace Hence.Core.Math

/-- `t = max ? P`. -/
def IsMax (P : Nat → Prop) (t : Nat) : Prop := P t ∧ ∀ z, P z → z ≤ t
/-- `t = min ? P`. -/
def IsMin (P : Nat → Prop) (t : Nat) : Prop := P t ∧ ∀ z, P z → t ≤ z

theorem IsMax.unique {P : Nat → Prop} {a b : Nat} (h : IsMax P a) (g : IsMax P b) : a = b :=
  Nat.le_antisymm (g.2 a h.1) (h.2 b g.1)
theorem IsMin.unique {P : Nat → Prop} {a b : Nat} (h : IsMin P a) (g : IsMin P b) : a = b :=
  Nat.le_antisymm (h.2 b g.1) (g.2 a h.1)
theorem IsMax.congr {P Q : Nat → Prop} {t : Nat} (same : ∀ x, P x ↔ Q x) (h : IsMax P t) :
    IsMax Q t := ⟨(same t).mp h.1,fun z q => h.2 z ((same z).mpr q)⟩
theorem IsMin.congr {P Q : Nat → Prop} {t : Nat} (same : ∀ x, P x ↔ Q x) (h : IsMin P t) :
    IsMin Q t := ⟨(same t).mp h.1,fun z q => h.2 z ((same z).mpr q)⟩

/-- Feasible points form an initial interval. -/
def Down (P : Nat → Prop) : Prop := ∀ a b, a ≤ b → P b → P a

/-- The least point outside an initial interval is the successor of the last point inside. -/
theorem IsMax.isMin {P : Nat → Prop} {t : Nat} (down : Down P) (h : IsMax P t) :
    IsMin (fun x => ¬ P x) (t+1) :=
  ⟨fun p => by have := h.2 _ p; omega,
    fun z out => Nat.lt_of_not_le fun le => out (down z t le h.1)⟩

/-- `min ? P` is undefined only for an empty set. -/
theorem isMin_exists {P : Nat → Prop} : (∃ t, IsMin P t) ↔ ∃ z, P z := by
  refine ⟨fun ⟨t,h⟩ => ⟨t,h.1⟩,fun ⟨z,h⟩ => ?_⟩
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases low : ∃ y, y < z ∧ P y
    · obtain ⟨y,lt,p⟩ := low
      exact ih y lt p
    · exact ⟨z,h,fun y p => Nat.le_of_not_lt fun lt => low ⟨y,lt,p⟩⟩

/-- `max ? P` is undefined only for an empty or an unbounded set. -/
theorem isMax_exists {P : Nat → Prop} : (∃ t, IsMax P t) ↔ (∃ z, P z) ∧ ∃ b, ∀ z, P z → z ≤ b := by
  refine ⟨fun ⟨t,h⟩ => ⟨⟨t,h.1⟩,t,h.2⟩,fun ⟨⟨z,p⟩,b,top⟩ => ?_⟩
  obtain ⟨t,h⟩ := (isMin_exists (P := fun b => ∀ z, P z → z ≤ b)).mpr ⟨b,top⟩
  refine ⟨t,?_,h.1⟩
  apply Classical.byContradiction
  intro out
  have pos : t ≠ 0 := fun e => out (by
    have := h.1 z p
    have : z = t := by omega
    exact this ▸ p)
  have := h.2 (t-1) fun y q => by
    have := h.1 y q
    have : y ≠ t := fun e => out (e ▸ q)
    omega
  omega

/-- Largest feasible point up to a bound, zero when there is none. A ghost
    term for invariants. No implementation evaluates it. -/
def largest (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n+1 => if P (n+1) then n+1 else largest P n

theorem largest_isMax {P : Nat → Prop} [DecidablePred P] {hi : Nat} (zero : P 0)
    (top : ∀ z, P z → z ≤ hi) : IsMax P (largest P hi) := by
  induction hi with
  | zero => exact ⟨zero,top⟩
  | succ n ih =>
    unfold largest
    split
    · next h => exact ⟨h,top⟩
    · next h =>
      refine ih fun z p => ?_
      have := top z p
      have : z ≠ n+1 := fun e => h (e ▸ p)
      omega

theorem IsMax.eq_largest {P : Nat → Prop} [DecidablePred P] {t hi : Nat} (h : IsMax P t)
    (zero : P 0) (top : ∀ z, P z → z ≤ hi) : t = largest P hi :=
  h.unique (largest_isMax zero top)

/-- Everything a verification condition needs about one solver loop.
    `Step s s'` is the relation established by one execution of the body.
    `rank` bounds the number of remaining executions, so `N` bounds the gas. -/
structure Loop {σ : Type} (done : σ → Prop) (Step : σ → σ → Prop) (post : σ → Prop)
    (start : σ) (N : Nat) where
  inv : σ → Prop
  rank : σ → Nat
  init : inv start
  bound : rank start ≤ N
  keep : ∀ s s', inv s → ¬ done s → Step s s' → inv s'
  drop : ∀ s s', inv s → ¬ done s → Step s s' → rank s' < rank s
  exit : ∀ s, inv s → done s → post s

/-- The contract for a deterministic body: the loop ends within `N` rounds. -/
theorem Loop.terminates {σ : Type} {done : σ → Prop} {Step : σ → σ → Prop} {post : σ → Prop}
    {start : σ} {N : Nat} (l : Loop done Step post start N) (next : σ → σ)
    (body : ∀ s, l.inv s → ¬ done s → Step s (next s)) :
    ∃ n s, n ≤ N ∧ s = Nat.repeat next n start ∧ done s ∧ post s := by
  suffices ∀ r n, l.inv (Nat.repeat next n start) → l.rank (Nat.repeat next n start) ≤ r →
      n + r ≤ N → ∃ n s, n ≤ N ∧ s = Nat.repeat next n start ∧ done s ∧ post s from
    this (l.rank start) 0 l.init (Nat.le_refl _) (by have := l.bound; omega)
  intro r
  induction r with
  | zero =>
    intro n i r b
    by_cases d : done (Nat.repeat next n start)
    · exact ⟨n,_,by omega,rfl,d,l.exit _ i d⟩
    · have := l.drop _ _ i d (body _ i d)
      omega
  | succ r ih =>
    intro n i h b
    by_cases d : done (Nat.repeat next n start)
    · exact ⟨n,_,by omega,rfl,d,l.exit _ i d⟩
    · have low := l.drop _ _ i d (body _ i d)
      exact ih (n+1) (l.keep _ _ i d (body _ i d)) (by change l.rank (next _) ≤ r; omega) (by omega)

end Hence.Core.Math
