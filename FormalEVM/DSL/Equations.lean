import FormalEVM.DSL.Core

namespace FormalEVM.DSL

inductive Update where
  | assign (key : Key) (value : Nat)
  | unknown (key : Key)
  | constrain (key : Key) (args : List Nat) (predicate : Expr)
  | credit (key : Key) (value : Nat)
  | debit (key : Key) (value : Nat)
  deriving Repr, DecidableEq

def Update.target : Update → Key
  | .assign k _ | .credit k _ | .debit k _ | .unknown k | .constrain k .. => k

structure Equation where
  bases : List (Option Nat) := []
  plus : Nat := 0
  minus : Nat := 0
  constraints : List (List Nat × Expr) := []
  deriving Repr, DecidableEq

/-- Keys have already been evaluated. Aliases therefore share one equation. -/
def equation (k : Key) : List Update → Equation
  | [] => {}
  | u :: us =>
    let tail := equation k us
    if u.target != k then tail else
    match u with
    | .assign _ v => {tail with bases := some v :: tail.bases}
    | .unknown _ => {tail with bases := none :: tail.bases}
    | .constrain _ args p => {tail with constraints := (args,p) :: tail.constraints}
    | .credit _ v => {tail with plus := tail.plus + v}
    | .debit _ v => {tail with minus := tail.minus + v}

def Equation.holds (eq : Equation) (start finish : Nat) : Prop :=
  let fits := fun v => eq.minus ≤ v ∧ finish + eq.minus = v + eq.plus
  -- Constraints are obligations on the complete simultaneous result.
  -- A false or undefined predicate gives no permission to revert.
  match eq.bases, eq.constraints with
  | [], [] => fits start
  | [some v], [] => fits v
  | [none], [] => ∃ v : Nat, fits v
  | [none], cs => (∃ v : Nat, fits v) ∧
      ∀ c ∈ cs, c.2.eval {args := finish :: c.1} = some 1
  | _, _ => False

def Equations (writes : List Update) (a b : State) : Prop :=
  ∀ k, (equation k writes).holds (a k) (b k)

def Equation.underfunded (eq : Equation) (start : Nat) : Bool :=
  match eq.bases with
  -- An inferred base cannot fund a debit, even if both owners coincide.
  | [] | [none] => decide (start < eq.minus)
  | [some v] => decide (v < eq.minus)
  | _ => false

def underfunded (a : State) (writes : List Update) : Bool :=
  writes.any fun u => (equation u.target writes).underfunded (a u.target)

/-- A conflict or a free variable is not an extra reason to revert.
    The caller must prove feasibility and resolve unknowns via invariants. -/
def Equation.known (eq : Equation) (start : Nat) : Option Nat := do
  if !eq.constraints.isEmpty then none else
  let v ← match eq.bases with
    | [] => some start
    | [some n] => some n
    | _ => none
  if eq.minus ≤ v then some (v - eq.minus + eq.plus) else none

variable {writes : List Update} {k : Key} {a b c : State}

theorem equation_untouched (h : ∀ u ∈ writes, u.target ≠ k) : equation k writes = {} := by
  induction writes with
  | nil => rfl
  | cons u us ih =>
    have head := h u (by simp)
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp [equation,head,tail]

theorem Equations.frame (eq : Equations writes a b) (h : ∀ u ∈ writes, u.target ≠ k) :
    b k = a k := by
  simpa [equation_untouched h, Equation.holds] using eq k

theorem Equation.known_iff {e : Equation} {x y : Nat} (h : none ∉ e.bases) :
    e.known x = some y ↔ e.holds x y := by
  rcases e with ⟨bases,plus,minus,cs⟩
  cases cs with
  | cons x xs =>
    cases bases with
    | nil => simp [known,holds]
    | cons hd tl =>
      cases hd <;> cases tl <;> simp_all [known,holds]
  | nil =>
    cases bases with
    | nil => simp [known,holds]; omega
    | cons head tail =>
      cases tail with
      | cons => simp [known,holds]
      | nil =>
        cases head with
        | none => simp at h
        | some v => simp [known,holds]; omega

theorem no_unknown (h : Update.unknown k ∉ writes) : none ∉ (equation k writes).bases := by
  induction writes with
  | nil => simp [equation]
  | cons u us ih =>
    have tail := ih (fun hx => h (List.mem_cons_of_mem _ hx))
    cases u <;> simp [equation,Update.target] <;> split <;> simp_all [eq_comm]

theorem Equations.agree (left : Equations writes a b) (right : Equations writes a c)
    (h : Update.unknown k ∉ writes) : b k = c k := by
  have lk := (Equation.known_iff (no_unknown h)).mpr (left k)
  have rk := (Equation.known_iff (no_unknown h)).mpr (right k)
  exact Option.some.inj (lk.symm.trans rk)

theorem Equations.self (eq : Equations [.debit k n, .credit k n] a b) :
    n ≤ a k ∧ b = a := by
  have atK := eq k
  simp [equation, Update.target, Equation.holds] at atK
  refine ⟨atK.1, funext fun j => ?_⟩
  by_cases h : j = k
  · subst j; exact atK.2
  · exact eq.frame (by simp [Update.target, Ne.symm h])

theorem self_underfunded (h : a k < n) :
    underfunded a [.debit k n, .credit k n] = true := by
  simp [underfunded, equation, Equation.underfunded, Update.target, h]

theorem self_covered (h : n ≤ a k) :
    Equations [.debit k n, .credit k n] a a := by
  intro j
  by_cases hj : k = j
  · subst j
    simp [equation, Update.target, Equation.holds, h]
  · simp [equation, Update.target, Equation.holds, hj]

end FormalEVM.DSL
