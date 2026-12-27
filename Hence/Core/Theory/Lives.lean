import Hence.Core.Theory.Model
import Hence.Core.Theory.Run

/-!
From the life of a contract to the states of its import. A theorem that speaks
about every `Life` is one about the deployed contract, see `Deployed.lean`, and
one that a search for a counterexample can refute. Its proof needs the readable
states, and the theorems below give them.
-/
namespace Hence.Core.Spec

variable {p : Core.Spec} [M : Model p]

/-- The name of the method, or `receive` for a plain payment. -/
abbrev Entered.method (c : Entered) : String := c.input.name
@[inherit_doc Entered.method] abbrev Call.method (c : Call) : String := c.toEntered.method

/-- A field of type `bool` holds 1 or 0. So a statement can say `h.now.closed = true`, and a proof sees `h.now.closed = 1`. -/
scoped instance : CoeDep Bool true Nat := ⟨1⟩
@[inherit_doc instCoeDepBoolTrueNat] scoped instance : CoeDep Bool false Nat := ⟨0⟩

/-- Who made the call, how much ether came with it, and the block time, as `caller`, `paid` and `now` in the source. -/
abbrev Entered.caller (c : Entered) : Nat := c.ctx.sender
@[inherit_doc Entered.caller] abbrev Entered.paid (c : Entered) : Nat := c.ctx.value
@[inherit_doc Entered.caller] abbrev Entered.time (c : Entered) : Nat := c.ctx.time
@[inherit_doc Entered.caller] abbrev Call.caller (c : Call) : Nat := c.toEntered.caller
@[inherit_doc Entered.caller] abbrev Call.paid (c : Call) : Nat := c.toEntered.paid
@[inherit_doc Entered.caller] abbrev Call.time (c : Call) : Nat := c.toEntered.time

/-- The call as `Model.History` lists it. -/
def Call.turn (c : Call) : M.Turn := ⟨c.ctx,c.method,c.acts.map (Act.seen M.view)⟩

omit M in
theorem entry_goes {d : Doors} {s : State} {c : Ctx} {i : Input} {xs : List Act} {o : Outcome} (h : (entry p d s c i).Goes xs o) :
    (p.enter s c i).Goes xs o := by
  cases d with
  | none => exact h
  | some ms =>
    unfold entry Spec.reenter at h
    dsimp only at h
    split at h
    · split at h
      · next e _ => cases e; exact h
      · exact (goes_fail.mp h).elim
    · exact (goes_fail.mp h).elim

/-- What others did while a call was waiting is a history too. So nothing has to be assumed about these calls. -/
theorem Succeeds.others {me now : Nat} {f : Flow} {acts : List Act} {ys : List Entered} {r : Outcome} (h : Succeeds p me now f acts ys r) :
    ∀ x ∈ acts, ∀ t, x.left = some t → Valid p t →
      (Beyond p.tables t x.state ∧ Valid p x.state) ∧ ∃ us, M.History (M.view t) us (M.view x.state) := by
  induction h using Succeeds.rec (motive_1 := fun _ _ s _ t _ => Valid p s →
      (Beyond p.tables s t ∧ Valid p t) ∧ ∃ us, M.History (M.view s) us (M.view t)) with
  | none _ d s v => exact ⟨⟨.refl _ _,v⟩,[],.nil (M.valid v)⟩
  | call c i real self time _ goes rest ih more v =>
    have fair : Fair p _ := fun x m t l v => (ih x m t l v).1
    have go := entry_goes goes.goes
    have one := M.call v real fair (fun x m t l v => (ih x m t l v).2) go
    have far := (enter_far M.closed v fair go).1.1
    obtain ⟨⟨b,w⟩,us,h⟩ := more one.1
    exact ⟨⟨far.trans b,w⟩,_,one.2.append h⟩
  | done r => intro x m; cases m
  | shut s a _ ih =>
    intro x m t l v
    rcases List.mem_cons.mp m with rfl | m
    · cases l
    · exact ih x m t l v
  | window a _ _ during ih =>
    intro x m t l v
    rcases List.mem_cons.mp m with rfl | m
    · cases l; exact during v
    · exact ih x m t l v

theorem Run.history {me : Nat} {s t : State} {cs : List Call} (h : Run p me s cs t) (valid : Valid p s) :
    Valid p t ∧ M.History (M.view s) (cs.map Call.turn) (M.view t) := by
  induction h with
  | nil => exact ⟨valid,.nil (M.valid valid)⟩
  | cons fits _ ih =>
    have others := fits.goes.others (M := M)
    have ⟨after,one⟩ := M.call valid fits.real (fun x m t l v => (others x m t l v).1) (fun x m t l v => (others x m t l v).2) fits.goes.goes
    have ⟨last,rest⟩ := ih after
    exact ⟨last,one.append rest⟩

/-- The state after the creation, and the one at the end of the life, in the form of the import. -/
abbrev Life.start (h : Life p) : M.State := M.view h.first.state
abbrev Life.now (h : Life p) : M.State := M.view h.state
/-- The calls with their callers, times and what they asked other contracts. -/
def Life.turns (h : Life p) : List M.Turn := h.calls.map Call.turn

theorem Life.birth (h : Life p) : Valid p h.first.state ∧ M.Created h.creator [] h.start :=
  M.birth (fun _ m => by cases m) h.born.goes

theorem Life.created (h : Life p) : M.Created h.creator [] h.start := h.birth.2

/-- All calls of a life are steps of the import. -/
theorem Life.history (h : Life p) : M.History h.start h.turns h.now := (h.run.history h.birth.1).2

theorem Life.valid (h : Life p) : M.Valid h.now := h.history.last

/-- What the constructor establishes and every call keeps holds in every life. -/
theorem Life.always {I : M.State → Prop} (h : Life p) (starts : ∀ c b, c.Real → c.self = h.me → M.Created c [] b → I b)
    (each : ∀ a c m xs b, M.Valid a → M.Valid b → c.Real → M.Step a c m xs b → I a → I b) : I h.now :=
  h.history.keeps each (starts _ _ h.born.real h.born.self h.created)

/-- The same for a contract that lets others in while it waits, see `Model.History.keeps_during`. -/
theorem Life.always_during {I : M.State → Prop} (h : Life p) (starts : ∀ c b, c.Real → c.self = h.me → M.Created c [] b → I b)
    (each : ∀ a c m xs b, M.Valid a → M.Valid b → c.Real → M.Step a c m xs b → I a →
      Model.Passes I xs ∧ ((∀ x ∈ xs, ∀ q, x.between = some q → I q.2) → I b)) : I h.now :=
  h.history.keeps_during each (starts _ _ h.born.real h.born.self h.created)

omit M in
/-- No call is earlier than the creation. -/
theorem Life.after_creation (h : Life p) : ∀ c ∈ h.calls, h.creator.time ≤ c.time := fun _ m =>
  List.rel_of_pairwise_cons h.ordered (List.mem_map_of_mem m)

omit M in
/-- Each call is at the time of any call before it, or later. -/
theorem Life.time_le (h : Life p) {pre post : List Call} {c : Call} (e : h.calls = pre ++ c :: post) : ∀ b ∈ pre, b.time ≤ c.time := by
  have all := h.ordered
  rw [e] at all
  have all := (List.pairwise_cons.mp all).2
  rw [List.map_append,List.pairwise_append] at all
  exact fun b m => all.2.2 _ (List.mem_map_of_mem m) _ (by simp)

omit M in
/-- Every call was made to this contract. -/
theorem Run.self {me : Nat} {s t : State} {cs : List Call} (h : Run p me s cs t) : ∀ c ∈ cs, c.ctx.self = me := by
  induction h with
  | nil => simp
  | cons fits _ ih => simpa using ⟨fits.self,ih⟩

end Hence.Core.Spec
