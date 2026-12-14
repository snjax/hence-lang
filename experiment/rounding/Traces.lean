import CurveProofs

/-! Specification-level refinement. An observation includes success/revert and
all other public results. Rejected requests are ordinary steps in the trace. -/
namespace Rounding
variable {S C A O P I : Type}

def run (step : S → A → S × O) (s : S) : List A → S × List O
  | [] => (s, [])
  | a :: tail =>
    let (t, out) := step s a
    let (last, outs) := run step t tail
    (last, out :: outs)

/-- The representation can be many-to-many. The obligation is universal for
every related point, including the ends of a certified interval. -/
def Refines (model : S → A → S × O) (machine : C → A → C × P)
    (observe : O → P) (rep : C → S → Prop) : Prop :=
  ∀ c s, rep c s → ∀ a, rep (machine c a).1 (model s a).1 ∧
    (machine c a).2 = observe (model s a).2

theorem history {model : S → A → S × O} {machine : C → A → C × P}
    {observe : O → P} {rep : C → S → Prop} (sim : Refines model machine observe rep)
    {c : C} {s : S} (init : rep c s) (actions : List A) :
    rep (run machine c actions).1 (run model s actions).1 ∧
    (run machine c actions).2 = (run model s actions).2.map observe := by
  induction actions generalizing c s with
  | nil => exact ⟨init,rfl⟩
  | cons a tail ih =>
    obtain ⟨state, out⟩ := sim c s init a
    obtain ⟨last, outs⟩ := ih state
    exact ⟨last, congrArg₂ List.cons out outs⟩

-- Two histories differing only in bookkeeping can have different machine
-- states. From the same mathematical state their future observations coincide.
theorem sameFuture {model : S → A → S × O} {machine : C → A → C × P}
    {observe : O → P} {rep : C → S → Prop} (sim : Refines model machine observe rep)
    {c₁ c₂ : C} {s : S} (one : rep c₁ s) (two : rep c₂ s) (tail : List A) :
    (run machine c₁ tail).2 = (run machine c₂ tail).2 :=
  (history sim one tail).2.trans (history sim two tail).2.symm

/-- Observable equivalence of two mathematical states. -/
def CanMerge (model : S → A → S × O) (observe : O → P) (s t : S) : Prop :=
  ∀ actions, (run model s actions).2.map observe = (run model t actions).2.map observe

theorem compression {model : S → A → S × O} {machine : C → A → C × P}
    {observe : O → P} {rep : C → S → Prop} (sim : Refines model machine observe rep)
    {c : C} {s t : S} (left : rep c s) (right : rep c t) : CanMerge model observe s t :=
  fun actions => (history sim left actions).2.symm.trans (history sim right actions).2

theorem mergeStep (model : S → A → S × O) (observe : O → P) (s t : S) :
    CanMerge model observe s t ↔ ∀ a,
      observe (model s a).2 = observe (model t a).2 ∧
      CanMerge model observe (model s a).1 (model t a).1 := by
  constructor
  · intro h a
    have he (tail : List A) := List.cons.inj (h (a :: tail))
    exact ⟨(he []).1, fun tail => (he tail).2⟩
  · intro h actions
    cases actions with
    | nil => rfl
    | cons a tail => exact congrArg₂ List.cons (h a).1 ((h a).2 tail)

/-! A positive flow pays the user, a negative flow collects from the user.
Amounts here are in the native atoms of each asset. -/
abbrev Reply (O I T : Type) := O × (I → T)
noncomputable def settle (o : Reply O I ℝ) : Reply O I ℤ := (o.1, fun i => ⌊o.2 i⌋)

theorem direction (p : ℝ) : 0 ≤ p - ⌊p⌋ ∧ p - ⌊p⌋ < 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le p), by linarith [Int.lt_floor_add_one p]⟩

theorem minimum (m : ℤ) (p : ℝ) : m ≤ ⌊p⌋ ↔ (m : ℝ) ≤ p := Int.le_floor

theorem subAtom {p ε : ℝ} (hp : 0 < p) (tiny : p < 1) (tol : ε < 1)
    (n : ℕ) (down : (n : ℝ) ≤ p) : ε * p < p - n := by
  have h : (n:ℝ) < 1 := down.trans_lt tiny
  have h' : n < 1 := by exact_mod_cast h
  have eq : n = 0 := by omega
  rw [eq, Nat.cast_zero, sub_zero]
  exact mul_lt_of_lt_one_left hp tol

-- The index may name an asset or a (user, asset) pair. No valuation across coins.
theorem cumulative (outputs : List (Reply O I ℝ)) (i : I) :
    ((outputs.map settle).map (fun o => ((o.2 i : ℤ) : ℝ))).sum ≤
      (outputs.map (fun o => o.2 i)).sum := by
  induction outputs with
  | nil => exact le_rfl
  | cons o rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (Int.floor_le _) ih

/-- The active state is exact mathematical information. An implementation
needs its own representation proof. Cash is tracked in signed atoms to make
solvency a proved invariant instead of hiding a deficit via Nat subtraction. -/
structure Vault (S I : Type) where
  active : S
  cash : I → ℤ

noncomputable def surplus (balance : S → I → ℝ) (v : Vault S I) (i : I) :=
  (v.cash i : ℝ) - balance v.active i

def credit (v : Vault S I) (extra : I → ℕ) : Vault S I :=
  ⟨v.active, fun i => v.cash i + (extra i : ℤ)⟩

theorem creditSurplus (balance : S → I → ℝ) (v : Vault S I) (extra : I → ℕ) (i : I) :
    surplus balance (credit v extra) i = surplus balance v i + extra i := by
  simp only [surplus, credit, Int.cast_add, Int.cast_natCast]
  ring

variable (model : S → A → S × Reply O I ℝ)

/-- Only the active state is passed to the pricing / guard / view function. -/
noncomputable def post (v : Vault S I) (a : A) : Vault S I × Reply O I ℤ :=
  let (next, result) := model v.active a
  let out := settle result
  (⟨next, fun i => v.cash i - out.2 i⟩, out)

theorem projection : Refines model (post model) settle (fun v s => v.active = s) := by
  rintro v s rfl a
  exact ⟨rfl,rfl⟩

theorem isolated (v w : Vault S I) (eq : v.active = w.active) (actions : List A) :
    (run (post model) v actions).2 = (run (post model) w actions).2 :=
  sameFuture (projection model) (s := w.active) eq rfl actions

theorem donation (v : Vault S I) (extra : I → ℕ) (actions : List A) :
    (run (post model) (credit v extra) actions).2 = (run (post model) v actions).2 :=
  isolated model (credit v extra) v rfl actions

-- Allow an arbitrary unsolicited credit before *each* action in a history.
noncomputable def interleave (v : Vault S I) (a : (I → ℕ) × A) :=
  post model (credit v a.1) a.2

theorem anyCredits (v : Vault S I) (actions : List ((I → ℕ) × A)) :
    (run (interleave model) v actions).2 =
      (run (post model) v (actions.map Prod.snd)).2 := by
  induction actions generalizing v with
  | nil => rfl
  | cons a tail ih =>
    simp only [run, List.map_cons, ih]
    exact congrArg (List.cons (settle (model v.active a.2).2))
      (isolated model (interleave model v a).1 (post model v a.2).1 rfl _)

-- Conservation is an independent obligation of the Real protocol, including
-- admin withdrawals. Reverts and pure views have zero flow.
def Conserves (balance : S → I → ℝ) : Prop :=
  ∀ s a i, balance (model s a).1 i = balance s i - (model s a).2.2 i

variable {model} {balance : S → I → ℝ}

theorem surplusStep (law : Conserves model balance) (v : Vault S I) (a : A) (i : I) :
    surplus balance v i ≤ surplus balance (post model v a).1 i ∧
    surplus balance (post model v a).1 i < surplus balance v i + 1 := by
  simp only [surplus, post, settle, Int.cast_sub, law v.active a i]
  have h := direction ((model v.active a).2.2 i)
  constructor <;> linarith

theorem reserves (law : Conserves model balance) (v : Vault S I) (actions : List A) (i : I) :
    surplus balance v i ≤ surplus balance (run (post model) v actions).1 i := by
  induction actions generalizing v with
  | nil => exact le_rfl
  | cons a rest ih => exact (surplusStep law v a i).1.trans (ih _)

theorem solvent (law : Conserves model balance) (safe : ∀ s i, 0 ≤ balance s i)
    (v : Vault S I) (init : ∀ i, 0 ≤ surplus balance v i) (actions : List A) (i : I) :
    0 ≤ (run (post model) v actions).1.cash i := by
  have h := (init i).trans (reserves law v actions i)
  have h' := (safe _ _).trans (sub_nonneg.mp h)
  exact_mod_cast h'
end Rounding
