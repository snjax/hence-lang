import FormalEVM.DSL.Fixed.Property
import FormalEVM.DSL.Fixed.PostExpr

/-! Method-specific relations on the entry and exit state of a successful
call. The name must select a unique method in the declared API. -/
namespace FormalEVM.DSL.Fixed.Post
abbrev Relation (σ : Type) := σ → Context → List Nat → σ → Prop

/-- A state-only check ignores the message and ABI fields. -/
def onState {σ : Type} (R : σ → σ → Prop) : Relation σ := fun s _ _ t => R s t

variable {σ : Type} {P : σ → Prop} {R : Relation σ}
    {ds : List (Endpoint σ)} {name : String} {d : Endpoint σ}

def Check (P : σ → Prop) (d : Endpoint σ) (R : Relation σ) : Prop :=
  ∀ s c xs, P s → c.Canonical → Flow.All (fun r => R s c xs r.state) (d.admit s c xs)

def Claim (P : σ → Prop) (ds : List (Endpoint σ)) (name : String)
    (R : Relation σ) : Prop :=
  ∃ d, ds.filter (fun e => e.header.name == name) = [d] ∧ Check P d R

theorem Claim.atMethod (h : Claim P ds name R) (mem : d ∈ ds) (method : d.header.name = name) :
    Check P d R := by
  obtain ⟨e,unique,safe⟩ := h
  have selected : d ∈ ds.filter (fun e => e.header.name == name) := List.mem_filter.mpr
    ⟨mem, by simp [method]⟩
  rw [unique, List.mem_singleton] at selected
  subst e
  exact safe

theorem Claim.success {s : σ} {c : Context} {xs : List Nat} {tr : Transcript}
    {locked static : Bool} {r : Result σ}
    (h : Claim P ds name R) (mem : d ∈ ds) (method : d.header.name = name)
    (pre : P s) (env : c.Canonical) (ok : d.run s c xs locked static tr = some (.success r)) :
    R s c xs r.state := by
  have safe := h.atMethod mem method
  unfold Endpoint.run at ok
  split at ok
  · cases tr <;> simp [Flow.replay] at ok
  next valid =>
    split at ok
    · split at ok <;> simp at ok
    have good := safe s c xs pre env
    simp at valid
    simp only [Endpoint.admit, valid.2, ite_true] at good
    exact good.success ok

/-- Introduce each actual word exactly once. Decoding the same list feeds
both the declared method and the assertion over its call arguments. -/
def Words : List Atom → (List Nat → Prop) → Prop
  | [], k => k []
  | t :: ts, k => ∀ x, t.accepts x = true → Words ts (fun xs => k (x :: xs))

theorem Words.apply {ts : List Atom} {k : List Nat → Prop} {xs : List Nat}
    (safe : Words ts k) (ok : accepts ts xs = true) : k xs := by
  induction ts generalizing xs k with
  | nil => cases xs <;> first | exact safe | contradiction
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact ih (k := fun ys => k (x :: ys)) (xs := xs) (safe x head) tail

theorem actionCheck {ts : List Field} {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, P s → c.Canonical → Words (ts.flatMap Field.layout) (fun xs =>
      Flow.All (fun r => R s c xs r.state) (applyArgs ts (f s c) xs))) :
    Check P (action name ts f) R := by
  intro s c xs init env
  unfold Endpoint.admit
  split
  next valid => exact (safe s c init env).apply valid
  · trivial

theorem queryCheck {ts : List Field} {out : Atom} {f : σ → Context → Args ts (Flow Nat)}
    (safe : ∀ s c, P s → c.Canonical → Words (ts.flatMap Field.layout) (fun xs => R s c xs s)) :
    Check P (query name ts out f) R := by
  intro s c xs init env
  unfold Endpoint.admit
  split
  next valid =>
    apply Flow.All.bind
    intro value
    apply Flow.All.bind
    exact fun _ => (safe s c init env).apply valid
  · trivial

macro "verify_fixed_post " "with " "[" defs:ident,* "]" " finish " close:tacticSeq : tactic =>
  `(tactic| (
    unfold Claim
    refine ⟨_, rfl, ?_⟩
    first | apply queryCheck | apply actionCheck
    intro s c pre ctx
    -- Decode words inside Decidable arguments as well. Otherwise the
    -- reducible guard rules can miss a bind and lose its success premise.
    simp (config := {implicitDefEqProofs := false, instances := true}) only
      [Words, List.flatMap_cons, List.flatMap_nil, Field.layout, List.cons_append,
      List.nil_append, List.replicate_succ, List.replicate_zero, Atom.accepts, decide_eq_true_eq, applyArgs, Field.decode, Atom.decode,
      List.headD_cons, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_nil,
      Field.Denote, Atom.Denote]
    intros
    try derive_with [Optional.exactAdd, Optional.exactSub, Property.exactMul, Property.exactDiv]
    all_goals try dsimp only
    all_goals try simp only [InWord, Context.Canonical, onState, PostExpr.word, $[$defs:ident],*,
      forall_const, and_true, true_and, true_implies, imp_self] at *
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro | ($close:tacticSeq)))

end FormalEVM.DSL.Fixed.Post
