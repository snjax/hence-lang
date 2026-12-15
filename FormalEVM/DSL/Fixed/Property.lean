import FormalEVM.DSL.Fixed.Bounds
import FormalEVM.DSL.Property.Order
import Lean.Elab.Tactic.ElabTerm

/-! Properties of a Fixed API, independent of deployment, layout and bytecode.
The same declaration must cover every method and every possible external reply. -/
namespace FormalEVM.DSL.Fixed.Property

variable {σ : Type}

/-- An arbitrary reference value turns a transition property into a state invariant.
The proof must re-establish the declared state condition on the same transitions. -/
def Claim (P : σ → Prop) (ds : List (Endpoint σ)) (measure : σ → Nat)
    (ord : DSL.Property.Order) : Prop :=
  ∀ baseline : Nat, Stable (fun s => P s ∧ ord.holds baseline (measure s)) ds

theorem reflexive (ord : DSL.Property.Order) (x : Nat) : ord.holds x x := by
  cases ord <;> simp [DSL.Property.Order.holds]

variable {P : σ → Prop} {ds : List (Endpoint σ)} {measure : σ → Nat}
  {ord : DSL.Property.Order} {d : Endpoint σ} {s : σ} {c : Context}
  {xs : List Nat} {locked static : Bool} {tr : Transcript}

/-- Every replayable answer preserves the state condition. Reverts and
static violations commit the entry state. An invalid transcript is no step. -/
private theorem after {ans : Answer (Result σ)}
    (keep : Stable P ds) (mem : d ∈ ds) (pre : P s) (env : c.Canonical)
    (ok : d.run s c xs locked static tr = some ans) : P (ans.after s) := by
  cases ans with
  | success r =>
    unfold Endpoint.run at ok
    split at ok
    · cases tr <;> simp [Flow.replay] at ok
    next valid =>
      split at ok
      · split at ok <;> simp at ok
      have h := keep d mem s c xs pre env
      simp at valid
      simp only [Endpoint.admit, valid.2, ite_true] at h
      exact h.success ok
  | _ => exact pre

theorem Claim.step {ans : Answer (Result σ)}
    (h : Claim P ds measure ord) (mem : d ∈ ds) (pre : P s) (env : c.Canonical)
    (ok : d.run s c xs locked static tr = some ans) :
    P (ans.after s) ∧ ord.holds (measure s) (measure (ans.after s)) :=
  after (h (measure s)) mem ⟨pre, reflexive _ _⟩ env ok

theorem Claim.success {r : Result σ}
    (h : Claim P ds measure ord) (mem : d ∈ ds) (pre : P s) (env : c.Canonical)
    (ok : d.run s c xs locked static tr = some (.success r)) :
    P r.state ∧ ord.holds (measure s) (measure r.state) :=
  h.step mem pre env ok

/-- A history uses the same canonical context bounds as `Stable`. -/
inductive History (ds : List (Endpoint σ)) (start : σ) : σ → Prop
  | nil : History ds start start
  | next {s c xs locked static tr d ans}
      (past : History ds start s) (mem : d ∈ ds) (env : Context.Canonical c)
      (ok : d.run s c xs locked static tr = some ans) :
      History ds start (ans.after s)

theorem Claim.histories {t : σ} (h : Claim P ds measure ord) (pre : P s)
    (calls : History ds s t) : P t ∧ ord.holds (measure s) (measure t) := by
  induction calls with
  | nil => exact ⟨pre, reflexive _ _⟩
  | next _ mem env ok ih => exact after (h (measure s)) mem ih env ok

/-- Keep exact results for measures that use checked products or quotients. -/
theorem exactMul {x y} :
    Optional (fun z => z = x * y ∧ InWord z) (Checked.mul x y) := by
  simp [Optional, Checked.mul, InWord]

theorem exactDiv {x y} :
    Optional (fun z => z = x / y ∧ y ≠ 0) (Checked.div x y) := by
  simp [Optional, Checked.div]

open Lean Elab Tactic

private def entries (xs : List (Endpoint σ)) := xs

/-- Normalize only the method list spine. The bodies remain unevaluated
until verify_bounds_by handles their declared inputs and guard facts. -/
private def prepare : TacticM Unit := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``Stable 3 do throwError "expected a Fixed property"
  let ty ← Meta.whnf (← Meta.inferType goal.appArg!)
  let mut xs := goal.appArg!
  let mut ds := #[]
  repeat
    xs ← Meta.whnf xs
    if xs.isAppOfArity ``List.nil 1 then break
    unless xs.isAppOfArity ``List.cons 3 do throwError "expected a static method table"
    ds := ds.push xs.appFn!.appArg!
    xs := xs.appArg!
  let table ← Meta.mkAppM ``entries #[← Meta.mkListLit ty.appArg! ds.toList]
  replaceMainGoal [← (← getMainGoal).change (mkApp goal.appFn! table)]

/-- Reuse the Fixed dataflow prover and expose just the residual scalar
conditions to the solver policy supplied by the caller. -/
elab "verify_fixed_property " "with " "[" defs:ident,* "]" " finish " close:tacticSeq : tactic => do
  evalTactic (← `(tactic| intro baseline))
  prepare
  evalTactic (← `(tactic| verify_bounds_by entries with
    [DSL.Property.Order.holds, Field.Denote, Atom.Denote, $[$defs:ident],*]
    using derive_with [Optional.exactAdd, Optional.exactSub, exactMul, exactDiv] finish (
      repeat' apply And.intro
      all_goals first | assumption | exact True.intro | ($close:tacticSeq))))

end FormalEVM.DSL.Fixed.Property
