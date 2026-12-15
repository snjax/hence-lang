import FormalEVM.DSL.Fixed.Bounds
import FormalEVM.DSL.Property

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

end FormalEVM.DSL.Fixed.Property
