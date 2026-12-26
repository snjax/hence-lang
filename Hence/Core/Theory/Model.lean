import Hence.Core.Theory.Whole

/-!
What an import gives, as one record. A theorem about histories needs nothing
else from a contract, so it is stated once, for every `Model`. The histories
here are those of the readable states. `Model.always` is induction over all
calls by anybody, and `Model.never_falls` the same for a quantity that no call
lowers: a claim about sequences becomes a claim about one call.
-/
namespace Hence.Core.Spec

structure Model (p : Core.Spec) where
  /-- One field for each table. -/
  State : Type
  view : Spec.State → State
  /-- The invariants and the types. -/
  Valid : State → Prop
  /-- A successful creation by the caller, with its calls to others. -/
  Created : Ctx → List Act → State → Prop
  /-- A successful call of any method. -/
  Step : State → Ctx → List Act → State → Prop
  closed : p.closed = true
  valid_iff : ∀ s, Holds p s ↔ Valid (view s)
  created : ∀ {c args xs o}, (p.create c args).Goes xs o → Created c xs (view o.state)
  stepped : ∀ {s c i xs o}, Spec.Valid p s → (p.enter s c i).Goes xs o → Step (view s) c xs (view o.state)

namespace Model
variable {p : Core.Spec} (M : Model p)

theorem valid {s : Spec.State} (h : Spec.Valid p s) : M.Valid (M.view s) :=
  (M.valid_iff s).mp ((valid_tidy h.tidy).mp h)

/-- One call: who made it, when and with how much ether, and what it asked others. -/
structure Turn where
  ctx : Ctx
  acts : List Act

/-- Calls by anybody, one after another, between states that satisfy the invariants. -/
inductive History : M.State → List Turn → M.State → Prop
  | nil {a} (valid : M.Valid a) : History a [] a
  | cons {a b d t ts} (valid : M.Valid a) (real : t.ctx.Real) (step : M.Step a t.ctx t.acts b) (rest : History b ts d) :
      History a (t :: ts) d

variable {M}

theorem History.first {a b : M.State} {ts : List Turn} (h : M.History a ts b) : M.Valid a := by
  cases h <;> assumption

theorem History.last {a b : M.State} {ts : List Turn} (h : M.History a ts b) : M.Valid b := by
  induction h with
  | nil v => exact v
  | cons _ _ _ _ ih => exact ih

theorem History.append {a b d : M.State} {ts us : List Turn} (h : M.History a ts b) (g : M.History b us d) :
    M.History a (ts ++ us) d := by
  induction h with
  | nil => exact g
  | cons v r s _ ih => exact .cons v r s (ih g)

/-- What each call keeps, every history keeps. -/
theorem History.keeps {I : M.State → Prop}
    (each : ∀ a c xs b, M.Valid a → M.Valid b → c.Real → M.Step a c xs b → I a → I b)
    {a b : M.State} {ts : List Turn} (h : M.History a ts b) (start : I a) : I b := by
  induction h with
  | nil => exact start
  | cons v r s rest ih => exact ih (each _ _ _ _ v rest.first r s start)

/-- A relation between the first and the last state that holds for one call and can be chained. -/
theorem History.relates {R : M.State → M.State → Prop} (refl : ∀ a, M.Valid a → R a a)
    (trans : ∀ a b d, M.Valid a → M.Valid b → M.Valid d → R a b → R b d → R a d)
    (each : ∀ a c xs b, M.Valid a → M.Valid b → c.Real → M.Step a c xs b → R a b)
    {a b : M.State} {ts : List Turn} (h : M.History a ts b) : R a b := by
  induction h with
  | nil v => exact refl _ v
  | cons v r s rest ih => exact trans _ _ _ v rest.first rest.last (each _ _ _ _ v rest.first r s) ih

/-- What one call can add to a quantity adds up over a history. With `gain = 0` the quantity never rises. -/
theorem History.adds {f : M.State → Int} {gain : Turn → Int}
    (each : ∀ a (t : Turn) b, M.Valid a → M.Valid b → t.ctx.Real → M.Step a t.ctx t.acts b → f b ≤ f a + gain t)
    {a b : M.State} {ts : List Turn} (h : M.History a ts b) : f b ≤ f a + (ts.map gain).sum := by
  induction h with
  | nil => simp
  | cons v r s rest ih =>
    have := each _ _ _ v rest.first r s
    simp only [List.map_cons,List.sum_cons]; omega

/-- A call of the specification is one of a history. -/
theorem call {s : Spec.State} {c : Ctx} {i : Input} {xs : List Act} {o : Outcome} (valid : Spec.Valid p s) (real : c.Real)
    (goes : (p.enter s c i).Goes xs o) :
    Spec.Valid p o.state ∧ M.History (M.view s) [⟨c,xs⟩] (M.view o.state) :=
  have after := (enter_far goes M.closed).2 valid
  ⟨after,.cons (M.valid valid) real (M.stepped valid goes) (.nil (M.valid after))⟩

/-- The state after the creation. -/
theorem birth {c : Ctx} {args : List Nat} {xs : List Act} {o : Outcome} (goes : (p.create c args).Goes xs o) :
    Spec.Valid p o.state ∧ M.Created c xs (M.view o.state) :=
  ⟨(create_far goes M.closed).1.2,M.created goes⟩

end Model
end Hence.Core.Spec
