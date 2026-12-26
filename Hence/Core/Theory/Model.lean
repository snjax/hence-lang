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
  Created : Ctx → List (Asked State) → State → Prop
  /-- A successful call, with the plain name of the method. It is `receive` for a plain payment. -/
  Step : State → Ctx → String → List (Asked State) → State → Prop
  /-- The same call with the numbers of its arguments and its results, for a contract that learns them from this one. -/
  Answers : State → Ctx → String → List Nat → List (Asked State) → State → List Nat → Prop
  closed : p.closed = true
  same : ∀ t t', Agree t t' p.tables ↔ view t' = view t
  valid_iff : ∀ s, Holds p s ↔ Valid (view s)
  created : ∀ {c args xs o}, Fair p xs → (p.create c args).Goes xs o → Created c (xs.map (Act.seen view)) (view o.state)
  stepped : ∀ {s c i xs o}, Spec.Valid p s → Fair p xs → (p.enter s c i).Goes xs o →
    Step (view s) c i.name (xs.map (Act.seen view)) (view o.state)
  answered : ∀ {s c i xs o}, Spec.Valid p s → Fair p xs → (p.enter s c i).Goes xs o →
    Answers (view s) c i.name i.args (xs.map (Act.seen view)) (view o.state) o.values

-- `hence_import` makes its model known, so that `h.now` for `h : Life Pool.spec` is a `Pool.State`.
attribute [class] Model

namespace Model
variable {p : Core.Spec} (M : Model p)

theorem valid {s : Spec.State} (h : Spec.Valid p s) : M.Valid (M.view s) :=
  (M.valid_iff s).mp ((valid_tidy h.tidy).mp h)

/-- One call: who made it, when and with how much ether, of which method, and what it asked others. -/
structure Turn where
  ctx : Ctx
  method : String
  acts : List (Asked M.State)

/-- Calls by anybody, one after another, between states that satisfy the invariants. Where a call let others in while it waited,
    what they did is a history too, `during`. -/
inductive History : M.State → List M.Turn → M.State → Prop
  | nil {a} (valid : M.Valid a) : History a [] a
  | cons {a b d t ts} (valid : M.Valid a) (real : t.ctx.Real) (step : M.Step a t.ctx t.method t.acts b) (during : Asked M.State → List M.Turn)
      (others : ∀ x ∈ t.acts, ∀ q, x.between = some q → History q.1 (during x) q.2) (rest : History b ts d) : History a (t :: ts) d

variable {M}

theorem History.first {a b : M.State} {ts : List M.Turn} (h : M.History a ts b) : M.Valid a := by
  cases h <;> assumption

theorem History.last {a b : M.State} {ts : List M.Turn} (h : M.History a ts b) : M.Valid b := by
  induction h with
  | nil v => exact v
  | cons _ _ _ _ _ _ _ ih => exact ih

theorem History.append {a b d : M.State} {ts us : List M.Turn} (h : M.History a ts b) (g : M.History b us d) :
    M.History a (ts ++ us) d := by
  induction h with
  | nil => exact g
  | cons v r s w o _ _ ih => exact .cons v r s w o (ih g)

/-- What each call keeps, every history keeps. -/
theorem History.keeps {I : M.State → Prop}
    (each : ∀ a c m xs b, M.Valid a → M.Valid b → c.Real → M.Step a c m xs b → I a → I b)
    {a b : M.State} {ts : List M.Turn} (h : M.History a ts b) (start : I a) : I b := by
  induction h with
  | nil => exact start
  | cons v r s _ _ rest _ ih => exact ih (each _ _ _ _ _ v rest.first r s start)

/-- The claim holds whenever others find the contract in the middle of the call, if it held whenever they left it before. -/
def Passes {σ : Type} (I : σ → Prop) : List (Asked σ) → Prop
  | [] => True
  | d :: ds => match d.between with
    | none => Passes I ds
    | some q => I q.1 ∧ (I q.2 → Passes I ds)

/-- The same for calls that let others in while they wait. The claim has to hold when others find the contract, and in return the
    proof may use it for the state that they leave. -/
theorem History.keeps_during {I : M.State → Prop}
    (each : ∀ a c m xs b, M.Valid a → M.Valid b → c.Real → M.Step a c m xs b → I a →
      Passes I xs ∧ ((∀ x ∈ xs, ∀ q, x.between = some q → I q.2) → I b))
    {a b : M.State} {ts : List M.Turn} (h : M.History a ts b) (start : I a) : I b := by
  induction h with
  | nil => exact start
  | @cons _ _ _ t _ v r s _ _ rest others ih =>
    have ⟨passes,last⟩ := each _ _ _ _ _ v rest.first r s start
    refine ih (last ?_)
    have : ∀ xs : List (Asked M.State), (∀ x ∈ xs, ∀ q, x.between = some q → I q.1 → I q.2) → Passes I xs →
        ∀ x ∈ xs, ∀ q, x.between = some q → I q.2 := by
      intro xs
      induction xs with
      | nil => intro _ _ _ m; cases m
      | cons d ds ih =>
        intro step passes x m q e
        have more := fun x m => step x (List.mem_cons_of_mem _ m)
        unfold Passes at passes
        cases k : d.between with
        | none =>
          rw [k] at passes
          rcases List.mem_cons.mp m with rfl | m
          · rw [k] at e; cases e
          · exact ih more passes x m q e
        | some q' =>
          rw [k] at passes
          have here := step d List.mem_cons_self q' k passes.1
          rcases List.mem_cons.mp m with rfl | m
          · rw [k] at e; cases e; exact here
          · exact ih more (passes.2 here) x m q e
    exact this t.acts others passes

/-- A relation between the first and the last state that holds for one call and can be chained. -/
theorem History.relates {R : M.State → M.State → Prop} (refl : ∀ a, M.Valid a → R a a)
    (trans : ∀ a b d, M.Valid a → M.Valid b → M.Valid d → R a b → R b d → R a d)
    (each : ∀ a c m xs b, M.Valid a → M.Valid b → c.Real → M.Step a c m xs b → R a b)
    {a b : M.State} {ts : List M.Turn} (h : M.History a ts b) : R a b := by
  induction h with
  | nil v => exact refl _ v
  | cons v r s _ _ rest _ ih => exact trans _ _ _ v rest.first rest.last (each _ _ _ _ _ v rest.first r s) ih

/-- The same for calls of a certain kind only, such as those of one method. -/
theorem History.relates_only {R : M.State → M.State → Prop} {kind : M.Turn → Prop} (refl : ∀ a, M.Valid a → R a a)
    (trans : ∀ a b d, R a b → R b d → R a d)
    (each : ∀ a c m xs b, M.Valid a → M.Valid b → c.Real → M.Step a c m xs b → kind ⟨c,m,xs⟩ → R a b)
    {a b : M.State} {ts : List M.Turn} (h : M.History a ts b) (only : ∀ t ∈ ts, kind t) : R a b := by
  induction h with
  | nil v => exact refl _ v
  | cons v r s _ _ rest _ ih =>
    exact trans _ _ _ (each _ _ _ _ _ v rest.first r s (only _ (by simp))) (ih fun t m => only t (by simp [m]))

/-- What one call can add to a quantity adds up over a history. With `gain = 0` the quantity never rises. -/
theorem History.adds {f : M.State → Int} {gain : M.Turn → Int}
    (each : ∀ a (t : M.Turn) b, M.Valid a → M.Valid b → t.ctx.Real → M.Step a t.ctx t.method t.acts b → f b ≤ f a + gain t)
    {a b : M.State} {ts : List M.Turn} (h : M.History a ts b) : f b ≤ f a + (ts.map gain).sum := by
  induction h with
  | nil => simp
  | cons v r s _ _ rest _ ih =>
    have := each _ _ _ v rest.first r s
    simp only [List.map_cons,List.sum_cons]; omega

/-- A call of the specification is one of a history, if what others did meanwhile is one. -/
theorem call {s : Spec.State} {c : Ctx} {i : Input} {xs : List Act} {o : Outcome} (valid : Spec.Valid p s) (real : c.Real) (fair : Fair p xs)
    (others : ∀ x ∈ xs, ∀ t, x.left = some t → Spec.Valid p t → ∃ us, M.History (M.view t) us (M.view x.state))
    (goes : (p.enter s c i).Goes xs o) :
    Spec.Valid p o.state ∧ M.History (M.view s) [⟨c,i.name,xs.map (Act.seen M.view)⟩] (M.view o.state) := by
  have ⟨⟨_,after⟩,far⟩ := enter_far M.closed valid fair goes
  have all : ∀ x : Asked M.State, ∃ us, x ∈ xs.map (Act.seen M.view) → ∀ q, x.between = some q → M.History q.1 us q.2 := by
    intro x
    by_cases m : x ∈ xs.map (Act.seen M.view)
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      cases l : y.left with
      | none => exact ⟨[],fun _ q e => by simp [Act.seen,l] at e⟩
      | some t =>
        obtain ⟨us,h⟩ := others y my t l (far y my t l).2.2.2
        exact ⟨us,fun _ q e => by simp only [Act.seen,l,Option.map_some,Option.some.injEq] at e; cases e; exact h⟩
    · exact ⟨[],fun h => (m h).elim⟩
  obtain ⟨us,all⟩ := Classical.skolem.mp all
  exact ⟨after,.cons (M.valid valid) real (M.stepped valid fair goes) us all (.nil (M.valid after))⟩

/-- The state after the creation. -/
theorem birth {c : Ctx} {args : List Nat} {xs : List Act} {o : Outcome} (fair : Fair p xs) (goes : (p.create c args).Goes xs o) :
    Spec.Valid p o.state ∧ M.Created c (xs.map (Act.seen M.view)) (M.view o.state) :=
  ⟨(create_far M.closed fair goes).1.2,M.created fair goes⟩

end Model
end Hence.Core.Spec
