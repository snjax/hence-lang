import Hence.Core.Theory.Model
import Hence.Core.Theory.Run

/-!
From the life of a contract to the states of its import. A theorem that speaks
about every `Life` is one about the deployed contract, see `Deployed.lean`, and
one that a search for a counterexample can refute. Its proof needs the readable
states, and the theorems below give them.
-/
namespace Hence.Core.Spec

-- `hence_import` makes its model known, so that `h.now` for `h : Life Pool.spec` is a `Pool.State`.
attribute [class] Model

variable {p : Core.Spec} [M : Model p]

/-- The call as `Model.History` lists it. -/
def Call.turn (c : Call) : Model.Turn := ⟨c.ctx,c.acts⟩

theorem Run.history {me : Nat} {s t : State} {cs : List Call} (h : Run p me s cs t) (valid : Valid p s) :
    Valid p t ∧ M.History (M.view s) (cs.map Call.turn) (M.view t) := by
  induction h with
  | nil => exact ⟨valid,.nil (M.valid valid)⟩
  | cons fits _ ih =>
    have ⟨after,one⟩ := M.call valid fits.real fits.goes.goes
    have ⟨last,rest⟩ := ih after
    exact ⟨last,one.append rest⟩

/-- The state after the creation, and the one at the end of the life, in the form of the import. -/
abbrev Life.start (h : Life p) : M.State := M.view h.first.state
abbrev Life.now (h : Life p) : M.State := M.view h.state
/-- The calls with their callers, times and what they asked other contracts. -/
def Life.turns (h : Life p) : List Model.Turn := h.calls.map Call.turn

theorem Life.created (h : Life p) : M.Created h.creator [] h.start := (M.birth h.born.goes).2

/-- All calls of a life are steps of the import. -/
theorem Life.history (h : Life p) : M.History h.start h.turns h.now := (h.run.history (M.birth h.born.goes).1).2

theorem Life.valid (h : Life p) : M.Valid h.now := h.history.last

/-- What the constructor establishes and every call keeps holds in every life. -/
theorem Life.always {I : M.State → Prop} (h : Life p) (starts : ∀ c b, c.Real → c.self = h.me → M.Created c [] b → I b)
    (each : ∀ a c xs b, M.Valid a → M.Valid b → c.Real → M.Step a c xs b → I a → I b) : I h.now :=
  h.history.keeps each (starts _ _ h.born.real h.born.self h.created)

omit M in
/-- Every call was made to this contract. -/
theorem Run.self {me : Nat} {s t : State} {cs : List Call} (h : Run p me s cs t) : ∀ c ∈ cs, c.ctx.self = me := by
  induction h with
  | nil => simp
  | cons fits _ ih => simpa using ⟨fits.self,ih⟩

end Hence.Core.Spec
