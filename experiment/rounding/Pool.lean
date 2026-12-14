import rounding.Boundary
import rounding.Traces

/-! A reference policy, not an assertion about the historical pool.
    Retained fees go to the active reserves. Rounding dust stays outside. -/
namespace Rounding.Pool
open Stable
noncomputable section

abbrev Coin := Fin 3
structure Params where
  ann : ℝ
  amp : 1 ≤ ann
  unit : Coin → ℝ
  positive : ∀ i, 0 < unit i
  keep : ℝ
  net : 0 < keep
  cap : keep ≤ 1

structure Book where
  atoms : Coin → ℝ
  funded : ∀ i, 0 < atoms i

/-- Order gives the input, output and untouched coin. -/
structure Request where
  order : Coin ≃ Coin
  input : ℕ
  positive : 0 < input

inductive Action
  | quote (q : Request)
  | swap (q : Request) (minimum : ℕ)

inductive Status
  | quote (amount : ℕ)
  | filled (amount : ℕ)
  | belowMinimum

variable (p : Params) (s : Book) (q : Request)

def coord (i : Coin) := s.atoms (q.order i) * p.unit (q.order i)
def dx := q.input * p.unit (q.order 0)
def rate := p.keep / p.unit (q.order 1)

theorem coordPos (i : Coin) : 0 < coord p s q i :=
  mul_pos (s.funded _) (p.positive _)

theorem dxPos : 0 < dx p q :=
  mul_pos (by exact_mod_cast q.positive) (p.positive _)

theorem ratePos : 0 < rate p q := div_pos p.net (p.positive _)

def gross := (grossExists p.amp (coordPos p s q 0) (coordPos p s q 1)
  (coordPos p s q 2) (dxPos p q)).choose

theorem onSurface : Gross p.ann (coord p s q 0) (coord p s q 1) (coord p s q 2)
    (dx p q) (gross p s q) :=
  (grossExists p.amp (coordPos p s q 0) (coordPos p s q 1)
    (coordPos p s q 2) (dxPos p q)).choose_spec

def netOut := rate p q * gross p s q
def amount := ⌊netOut p s q⌋₊

theorem certificate (n : ℕ) :
    let ok := allowed p.ann (coord p s q 0) (coord p s q 1) (coord p s q 2)
      (dx p q) (rate p q)
    (ok n ∧ ¬ ok (n+1)) ↔ amount p s q = n :=
  exactPayout p.amp (coordPos p s q 0) (coordPos p s q 1) (coordPos p s q 2)
    (dxPos p q) (ratePos p q) (onSurface p s q) n

theorem netPos : 0 < netOut p s q := mul_pos (ratePos p q) (onSurface p s q).1

theorem netBound : netOut p s q < s.atoms (q.order 1) := by
  unfold netOut rate
  rw [div_mul_eq_mul_div, div_lt_iff₀ (p.positive _)]
  exact (mul_le_of_le_one_left (onSurface p s q).1.le p.cap).trans_lt (onSurface p s q).2.1

theorem accepts (m : ℕ) : m ≤ amount p s q ↔ (m:ℝ) ≤ netOut p s q :=
  Nat.le_floor_iff (netPos p s q).le

def flow (i : Coin) : ℝ :=
  if i = q.order 0 then -(q.input : ℝ)
  else if i = q.order 1 then netOut p s q
  else 0

theorem paid : ⌊flow p s q (q.order 1)⌋ = (amount p s q : ℤ) := by
  have ne : q.order 1 ≠ q.order 0 := q.order.injective.ne (by decide)
  simp only [flow, ite_eq_right ne, ite_true]
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_natCast]
  exact (Nat.floor_eq_iff (netPos p s q).le).mp rfl

theorem received : ⌊flow p s q (q.order 0)⌋ = -(q.input : ℤ) := by
  simp only [flow, ite_true]
  simpa using (Int.floor_intCast (R := ℝ) (-(q.input:ℤ)))

def update : Book where
  atoms i := s.atoms i - flow p s q i
  funded i := by
    apply sub_pos.mpr
    unfold flow
    split
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt (s.funded _)
    · split
      · next h => rw [h]; exact netBound p s q
      · exact s.funded _

def step (a : Action) : Book × Reply Status Coin ℝ :=
  match a with
  | .quote r => (s, .quote (amount p s r), fun _ => 0)
  | .swap r m =>
    if m ≤ amount p s r then (update p s r, .filled (amount p s r), flow p s r)
    else (s, .belowMinimum, fun _ => 0)

theorem conservation : Conserves (step p) Book.atoms := by
  intro b a i
  cases a with
  | quote => simp [step]
  | swap r m =>
    by_cases h : m ≤ amount p b r
    · simp [step, h, update]
    · simp [step, h]

abbrev State := Vault Book Coin
def execute := post (step p)

theorem historyExact (v : State) (actions : List Action) :
    (run (execute p) v actions).1.active = (run (step p) v.active actions).1 ∧
    (run (execute p) v actions).2 = (run (step p) v.active actions).2.map settle :=
  history (projection (step p)) (c := v) (s := v.active) rfl actions

theorem noInfluence (v w : State) (same : v.active = w.active) (actions : List Action) :
    (run (execute p) v actions).2 = (run (execute p) w actions).2 :=
  isolated (step p) v w same actions

theorem covered (v : State) (init : ∀ i, 0 ≤ surplus Book.atoms v i)
    (actions : List Action) (i : Coin) :
    0 ≤ (run (execute p) v actions).1.cash i ∧
    surplus Book.atoms v i ≤ surplus Book.atoms (run (execute p) v actions).1 i :=
  ⟨solvent (conservation p) (fun b j => (b.funded j).le) v init actions i,
   reserves (conservation p) v actions i⟩
end
end Rounding.Pool
